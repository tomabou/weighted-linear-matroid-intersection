import WMI.GXRankSlot

/-!
# Executing the fused scan

A single induction keeps the unconsumed suffix of the radix output,
and proves that every scattered rank is final.  The disjointness
argument uses the bijection of the *executed* radix passes.
-/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix

variable {b p a q src i m k n : ℕ} {s t : State b} {es : List Adjust.Entry}

def Visits (s : State b) (src : ℕ) : List (Fin n) → Prop
  | [] => True
  | j :: js => s.mem (word b src) = word b j.val ∧ Visits s (src+1) js

theorem Visits.move {js : List (Fin n)} (h : Visits s src js)
    (lo : p ≤ src) (hi : src+js.length < 2^b)
    (fr : ∀ x : Word b, p ≤ x.val → t.mem x = s.mem x) : Visits t src js := by
  induction js generalizing src with
  | nil => trivial
  | cons j js ih =>
    rw [List.length_cons] at hi
    refine ⟨?_,ih h.2 (by omega) (by omega)⟩
    rw [fr _ (by rw [word_exact (by omega)];exact lo)]
    exact h.1

theorem Small.word {es : List Adjust.Entry} (h : Small es)
    (room : Bounds b a p es.length) (j : Fin es.length) : rawAt es j < 2^b := by
  have hj := h j
  rw [base,←Nat.pow_mul] at hj
  exact hj.trans_le (Nat.pow_le_pow_right (by decide) room.span)

theorem sweep {js : List (Fin es.length)} (room : Bounds b a p es.length) (small : Small es)
    (h : Ready s src a q js.length i m k) (vis : Visits s src js)
    (data : ∀ j : Fin es.length, s.mem (word b (q+j.val)) = word b (rawAt es j))
    (lo : p ≤ src) (hi : src+js.length ≤ q) (fit : q+es.length < 2^b)
    (nd : js.Nodup) (hm : m < 2^b)
    (rk : numbers i m k (js.map (rawAt es)) = (js.map (rawAt es)).map (compress (levels es))) :
    ∃ t, Exec (.loop 64 visit) s (16*js.length+1) t ∧
      (∀ j ∈ js, t.mem (word b (a+4*j.val+1)) = word b (compress (levels es) (rawAt es j))) ∧
      ∀ x : Word b, (∀ j ∈ js, x.val ≠ a+4*j.val+1) → t.mem x = s.mem x := by
  induction js generalizing s src i m k with
  | nil => exact ⟨s,.stop h.count,fun _ hj => by contradiction,fun _ _ => rfl⟩
  | cons j js ih =>
    rw [List.length_cons] at h hi
    simp only [List.map_cons,numbers,List.cons.injEq] at rk
    obtain ⟨hj,nd'⟩ := List.nodup_cons.mp nd
    have hj' := j.isLt
    have ha := room.above
    have out : a+4*j.val+1 < p := by omega
    have ne : s.reg 64 ≠ word b 0 := by rw [h.count];exact nonzero (by omega) (by omega)
    obtain ⟨u,eu,hu,mu⟩ := h.step vis.1 (data j) (by omega) (small.word room _) hm
    have fr (x : Word b) (hx : x.val ≠ a+4*j.val+1) : u.mem x = s.mem x := by
      rw [mu,State.write_ne]
      intro e
      apply hx
      rw [e,word_exact (by omega)]
    have vis' : Visits u (src+1) js :=
      Visits.move (p:=p) vis.2 (by omega) (by omega) (fun x hx => fr x (by omega))
    have data' (l : Fin es.length) : u.mem (word b (q+l.val)) = word b (rawAt es l) := by
      have := l.isLt
      rw [fr _ (by rw [word_exact (by omega)];omega),data l]
    obtain ⟨t,et,slots,mem⟩ := ih hu vis' data' (by omega) (by omega) nd'
      (small.word room _) rk.2
    refine ⟨t,?_,?_,?_⟩
    · rw [List.length_cons,show 16*(js.length+1)+1=1+14+1+(16*js.length+1) by omega]
      exact .more ne eu et
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [mem _ ?_,mu,State.write_eq,rk.1]
        intro v hv
        rw [word_exact (by omega)]
        intro eq
        exact hj ((Fin.ext (by omega : l.val=v.val)).symm ▸ hv)
      · exact slots l hl
    · intro x hx
      exact (mem _ (fun l hl => hx l (List.mem_cons_of_mem _ hl))).trans
        (fr x (hx j List.mem_cons_self))

end WMI.GX.Net.Physical.Book.Link.Rank
