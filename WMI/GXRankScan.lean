import WMI.GXRankLoop

/-!
# Returning normalized priorities in permanent order

The machine never materializes this specification's list of indices;
it reads those indices directly from the radix permutation and writes
in place to the priority fields, with an external memory frame.
-/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix

variable {b p a n : ℕ} {s t : State b} {es : List Adjust.Entry}
  {ord : Equiv.Perm (Fin es.length)}

def indices (ord : Equiv.Perm (Fin n)) := (List.finRange n).map ord

theorem all_indices (ord : Equiv.Perm (Fin n)) (j : Fin n) : j ∈ indices ord :=
  List.mem_map.mpr ⟨ord.symm j,List.mem_finRange _,ord.apply_symm_apply _⟩

theorem index_perm (ord : Equiv.Perm (Fin n)) : (indices ord).Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map ord.injective)
    (List.nodup_finRange n)).mpr (fun j => iff_of_true (all_indices _ j) (List.mem_finRange _))

theorem sorted_keys (h : ListOrder s p es ord) :
    numbers 0 0 0 ((indices ord).map (rawAt es)) =
      ((indices ord).map (rawAt es)).map (compress (levels es)) := by
  have eq : (List.finRange es.length).map (rawAt es) = levels es := by
    apply List.ext_getElem (by simp [levels])
    intro i hi hj
    simp only [levels,List.getElem_map,List.getElem_finRange]
    rfl
  apply sorted_ranks
  · rw [←eq]
    exact (index_perm ord).map _
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [indices,List.getElem_map,List.getElem_finRange]
    exact h.sorted (Nat.le_of_lt hij)

theorem visits_of {js : List (Fin n)}
    (h : ∀ j : Fin js.length, s.mem (word b (p+j.val)) = word b js[j].val) :
    Visits s p js := by
  induction js generalizing p with
  | nil => trivial
  | cons j js ih =>
    refine ⟨h ⟨0,Nat.succ_pos _⟩,ih ?_⟩
    intro i
    rw [show p+1+i.val=p+(i.val+1) by omega]
    exact h ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩

theorem index_visits (h : ListOrder s p es ord) : Visits s p (indices ord) := by
  apply visits_of
  rintro ⟨j,hj⟩
  have hj' : j < es.length := by simpa [indices] using hj
  simp only [indices,Fin.getElem_fin,List.getElem_map,List.getElem_finRange]
  exact h.data ⟨j,hj'⟩

theorem after_scatter (tape : Adjust.Tape s a es) (fit : a+4*es.length < 2^b)
    (slots : ∀ j : Fin es.length,
      t.mem (word b (a+4*j.val+1)) = word b (compress (levels es) (rawAt es j)))
    (fr : ∀ x : Word b, (∀ j : Fin es.length, x.val ≠ a+4*j.val+1) → t.mem x = s.mem x) :
    Adjust.Tape t a (es.map (normalize (levels es))) := by
  apply build_tape
  rintro ⟨j,hj⟩
  rw [List.length_map] at hj
  let l : Fin es.length := ⟨j,hj⟩
  have h := tape_at tape l
  have hi := compress_le_length (levels es) (rawAt es l)
  rw [show (levels es).length = es.length by simp [levels]] at hi
  simp only [Fin.getElem_fin,List.getElem_map]
  refine ⟨?_,?_,?_,?_⟩
  · rw [fr _ (by intro v;rw [word_exact (by omega)];omega)]
    exact h.price
  · change (t.mem (word b (a+4*l.val+1))).val = _
    rw [slots,word_exact (by omega)]
    rfl
  · rw [fr _ (by intro v;rw [word_exact (by omega)];omega)]
    exact h.distance
  · rw [fr _ (by intro v;rw [word_exact (by omega)];omega)]
    exact h.edited

theorem scan (room : Bounds b a p es.length) (small : Small es)
    (tape : Adjust.Tape s a es) (h : ListOrder s p es ord)
    (keys : s.reg 240 = word b a) (count : s.reg 241 = word b es.length)
    (loc : s.reg 242 = word b p) (aux : s.reg 135 = word b (region p es.length).keys) :
    ∃ t, Exec scanCode s (7+(16*es.length+1)) t ∧
      Adjust.Tape t a (es.map (normalize (levels es))) ∧
      (∀ x : Word b, x.val < a ∨ a+4*es.length ≤ x.val → t.mem x = s.mem x) := by
  have len : (indices ord).length = es.length := by simp [indices]
  have init : Ready (execute beginScan s) p a (region p es.length).keys
      (indices ord).length 0 0 0 := by
    rw [len]
    exact ⟨loc,count,rfl,rfl,rfl,rfl,rfl,aux,keys⟩
  have v : Visits (execute beginScan s) p (indices ord) :=
    Visits.move (p:=p) (index_visits h) le_rfl (by rw [len];have := room.cells;omega) (fun _ _ => rfl)
  obtain ⟨t,e,u,f⟩ := sweep room small init v h.keys le_rfl
    (by rw [len]; change p+es.length ≤ p+es.length+es.length+base es.length;omega)
    room.fits ((List.nodup_finRange _).map ord.injective) (Nat.two_pow_pos _) (sorted_keys h)
  rw [len] at e
  refine ⟨t,.seq (block_exec _ _) e,?_,?_⟩
  · apply after_scatter tape (room.above.trans_lt (by have := room.cells;omega))
    · exact fun j => u j (all_indices _ _)
    · exact fun x hx => f x (fun j _ => hx j)
  · intro x hx
    exact f _ (by intro j _;have := j.isLt;omega)

end WMI.GX.Net.Physical.Book.Link.Rank
