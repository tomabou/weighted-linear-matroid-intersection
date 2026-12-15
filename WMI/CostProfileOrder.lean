import WMI.CostRadixSort
import WMI.TensorRecursion

/-!
# Transport a sorted-coordinate tensor profile to original indices

The mathematical certificate is invariant under the sort permutation.
The physical program maps each surviving sorted rank through the order
tape in place, preserving the count and original prepared data.
-/
namespace WMI.Cost.ProfileOrder
open WMI.RAM WMI.Contract WMI.Cold WMI.TensorPrune
noncomputable section

variable {F : Type} [Field F] {b Q r n d k P G i m : ℕ} {a : Problem F r n}
variable {s t start : State b} {ord : Equiv.Perm (Fin n)} {keep : Finset (Fin n)}

def columns (A : Matrix (Fin r) (Fin n) F) (ord : Equiv.Perm (Fin n)) :=
  A.submatrix id ord

theorem profile_pull (h : ReplacementProfile (columns a.left ord) (columns a.right ord)
    (a.weight ∘ ord) keep) :
    ReplacementProfile a.left a.right a.weight (keep.map ord.toEmbedding) := by
  intro e he
  have hf : ord.symm e ∉ keep := by
    intro hh
    apply he
    exact Finset.mem_map.mpr ⟨ord.symm e,hh,ord.apply_symm_apply e⟩
  have hw := h (ord.symm e) hf
  have hg (j : Fin n) : productColumn (columns a.left ord) (columns a.right ord) j =
      productColumn a.left a.right (ord j) := rfl
  rw [hg,ord.apply_symm_apply] at hw
  refine (Submodule.span_mono ?_) hw
  rintro x ⟨j,hj,rfl⟩
  exact ⟨ord j,⟨Finset.mem_map.mpr ⟨j,hj.1,rfl⟩,
    by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hj.2⟩,(hg j).symm⟩

/-- The selected compact ranks retain the input's original label set,
in whatever enumeration the selection implementation emitted. -/
def rename (ord : Equiv.Perm (Fin n)) (keep : Finset (Fin n)) :
    Wide.Kept keep ≃ Wide.Kept (keep.map ord.toEmbedding) where
  toFun j := ⟨ord j.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩
  invFun e := ⟨ord.symm e.val,by
    obtain ⟨j,hj,hje⟩ := Finset.mem_map.mp e.property
    have eq : ord j = e.val := hje
    rw [←eq,ord.symm_apply_apply]
    exact hj⟩
  left_inv j := Subtype.ext (ord.symm_apply_apply _)
  right_inv j := Subtype.ext (ord.apply_symm_apply _)

theorem same_card (ord : Equiv.Perm (Fin n)) (keep : Finset (Fin n)) :
    (keep.map ord.toEmbedding).card = keep.card := Finset.card_map _

def reorder (ord : Equiv.Perm (Fin n)) (lab : Fin keep.card ≃ Wide.Kept keep) :
    Fin (keep.map ord.toEmbedding).card ≃ Wide.Kept (keep.map ord.toEmbedding) :=
  (finCongr (same_card ord keep)).trans (lab.trans (rename ord keep))

@[simp] theorem reorder_val (ord : Equiv.Perm (Fin n)) (lab : Fin keep.card ≃ Wide.Kept keep)
    (i : Fin (keep.map ord.toEmbedding).card) :
    (reorder ord lab i).val = ord ((lab (finCongr (same_card ord keep) i)).val) := rfl

def setup : List Op := [.lit 172 1,.load 170 191,.alu .add 171 191 172]
def body : List Op :=
  [.load 173 171,.alu .add 173 132 173,.load 173 173,.store 171 173,
   .alu .add 171 171 172,.alu .sub 170 170 172]
def code := Cmd.seq (block setup) (.loop 170 (block body))
def clocks (k : ℕ) := 8*k+4

structure Input (s : State b) (P : ℕ) (ord : Equiv.Perm (Fin n)) (lab : Fin k → Fin n) (r : ℕ) : Prop where
  profileReg : s.reg 191 = word b P
  sortReg : s.reg 132 = word b (Radix.layout r n).src
  count : s.mem (word b P) = word b k
  tape : ∀ j, s.mem (word b (Gather.selected P j.val)) = word b (lab j).val
  order : ∀ j, s.mem (word b ((Radix.layout r n).src+j.val)) = word b (ord j).val

structure Room (b r n k P : ℕ) : Prop where
  distinct : (Radix.layout r n).src+n ≤ P
  fit : P+1+k < 2^b

variable {lab : Fin k → Fin n}

structure Scan (start s : State b) (P : ℕ) (ord : Equiv.Perm (Fin n))
    (lab : Fin k → Fin n) (r i : ℕ) : Prop where
  count : s.reg 170 = word b (k-i)
  ptr : s.reg 171 = word b (Gather.selected P i)
  one : s.reg 172 = word b 1
  input : s.reg 132 = word b (Radix.layout r n).src
  done : ∀ j : Fin k, j.val < i →
    s.mem (word b (Gather.selected P j.val)) = word b (ord (lab j)).val
  todo : ∀ j : Fin k, i ≤ j.val →
    s.mem (word b (Gather.selected P j.val)) = word b (lab j).val
  frame : ∀ z : Word b, z.val ≤ P ∨ P+1+k ≤ z.val → s.mem z = start.mem z
  profileReg : s.reg 191 = start.reg 191
  outputReg : s.reg 192 = start.reg 192

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

theorem start_pass (h : Input s P ord lab r) : Scan s (execute setup s) P ord lab r 0 := by
  refine ⟨?_,?_,rfl,h.sortReg,fun _ h => False.elim (by omega),fun j _ => h.tape j,
    fun _ _ => rfl,rfl,rfl⟩
  · change s.mem (s.reg 191) = _
    rw [h.profileReg,h.count,Nat.sub_zero]
  · change Bin.eval .add (s.reg 191) (word b 1) = _
    rw [h.profileReg,add];rfl

theorem store {i : ℕ} (h : Scan start s P ord lab r i) (g : Input start P ord lab r)
    (room : Room b r n k P) (hi : i<k) (z : Word b) :
    (execute body s).mem z =
      if z=word b (Gather.selected P i) then word b (ord (lab ⟨i,hi⟩)).val else s.mem z := by
  change (if z=s.reg 171 then s.mem (Bin.eval .add (s.reg 132) (s.mem (s.reg 171))) else s.mem z) = _
  let j : Fin k := ⟨i,hi⟩
  have ht : s.mem (word b (Gather.selected P i)) = word b (lab j).val := h.todo j le_rfl
  have hd := room.distinct
  have hf := room.fit
  have he : (Radix.layout r n).src+(lab j).val < P := by omega
  rw [h.ptr,h.input,ht,add,h.frame _ (.inl (by rw [word_exact (by omega)];omega)),g.order]

theorem one {i : ℕ} (h : Scan start s P ord lab r i) (g : Input start P ord lab r)
    (room : Room b r n k P) (hi : i<k) : Scan start (execute body s) P ord lab r (i+1) := by
  have hf := room.fit
  have frame (z : Word b) (hn : z.val ≠ Gather.selected P i) :
      (execute body s).mem z = s.mem z := by
    rw [store h g room hi z,ite_eq_right]
    intro he
    rw [he,word_exact (by unfold Gather.selected;omega)] at hn
    exact hn rfl
  refine ⟨?_,?_,h.one,h.input,?_,?_,?_,h.profileReg,h.outputReg⟩
  · change Bin.eval .sub (s.reg 170) (s.reg 172) = _
    rw [h.one]
    have he : (s.reg 170).val = k-i-1+1 := by rw [h.count,word_exact (by omega)];omega
    apply Fin.ext
    rw [WMI.Cost.Digit.dec he,word_exact (by omega)]
    omega
  · change Bin.eval .add (s.reg 171) (s.reg 172) = _
    rw [h.ptr,h.one,add];rfl
  · intro j hj
    by_cases he : j.val=i
    · have he' : j=⟨i,hi⟩ := Fin.ext he
      subst j
      rw [store h g room hi,ite_eq_left rfl]
    · rw [frame _ (by rw [word_exact (by unfold Gather.selected;omega)];unfold Gather.selected;omega)]
      exact h.done j (by omega)
  · intro j hj
    rw [frame _ (by rw [word_exact (by unfold Gather.selected;omega)];unfold Gather.selected;omega)]
    exact h.todo j (by omega)
  · intro z hz
    exact (frame z (by unfold Gather.selected;omega)).trans (h.frame z hz)

theorem scan (h : Scan start s P ord lab r i) (g : Input start P ord lab r)
    (room : Room b r n k P) (hm : i+m=k) :
    ∃ t, Exec (.loop 170 (block body)) s (8*m+1) t ∧ Scan start t P ord lab r k := by
  induction m generalizing s i with
  | zero =>
    have he : i=k := by omega
    subst i
    exact ⟨s,Exec.stop (by rw [h.count,Nat.sub_self]),h⟩
  | succ m ih =>
    have hf := room.fit
    have hn : s.reg 170 ≠ word b 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [h.count,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨t,ht,hs⟩ := ih (one h g room (by omega)) (by omega)
    rw [show 8*(m+1)+1=1+6+1+(8*m+1) by omega]
    exact ⟨t,Exec.more hn (block_exec body s) ht,hs⟩

theorem execution (h : Input s P ord lab r) (room : Room b r n k P) :
    ∃ t, Exec code s (clocks k) t ∧ Scan s t P ord lab r k := by
  obtain ⟨t,ht,hs⟩ := scan (start_pass h) h room (Nat.zero_add _)
  rw [show clocks k=3+(8*k+1) by unfold clocks;omega]
  exact ⟨t,Exec.seq (block_exec setup _) ht,hs⟩

end
end WMI.Cost.ProfileOrder

