import WMI.SearchSpliceControl

/-! # No padding calls: the live mask alone certifies slot validity -/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}

def Inside (C : Slots b) (stripe lane : ℕ) :=
  ∃ x ∈ C.cols, C.chunk x=stripe ∧ (C.lane x).val=lane

def Valid (C : Slots b) (s : State b) (p n q : ℕ) :=
  ∀ j < C.k, ∀ i : Fin b, true ∈ Mask.samples s i (p+j*n) q → Inside C j i.val

theorem fresh_only {mask : List Bool} {seen : Bool} (h : true ∈ Mask.hits seen mask) :
    true ∈ mask := by
  induction mask generalizing seen with
  | nil => contradiction
  | cons x xs ih =>
    rw [Mask.hits,List.mem_cons] at h
    rcases h with e | e
    · simp at e
      exact List.mem_cons.mpr (.inl e.1.symm)
    · exact List.mem_cons_of_mem _ (ih e)

theorem Valid.sweep (h : Valid C s p n q) (masks : ∀ j < C.k, ∀ i : Fin b,
    Mask.samples t i (p+j*n) q = Mask.hits false (Mask.samples s i (p+j*n) q)) :
    Valid C t p n q := by
  intro j hj i hi
  rw [masks _ hj] at hi
  exact h _ hj i (fresh_only hi)

theorem Valid.tail (h : Valid C s p n (q+1)) : Valid C s (p+1) n q := by
  intro j hj i hi
  apply h _ hj
  rw [Mask.samples,show p+j*n+1=p+1+j*n by omega]
  exact List.mem_cons_of_mem _ hi

theorem chains (s : State b) (p n k : ℕ) :
    ∀ xs ∈ chunks s p n k, xs.Pairwise (· < ·) := by
  induction k generalizing p with
  | zero => simp [chunks]
  | succ k ih =>
    rw [chunks,List.forall_mem_cons]
    exact ⟨(Lanes.full _).increasing,ih _⟩

theorem Valid.head (h : Valid C s p n (q+1)) :
    C.Clean (chunks s p n C.k) := by
  refine ⟨chains _ _ _ _,?_⟩
  intro j i hi
  unfold Lane at hi
  have hj : j < C.k := by
    by_contra! hge
    rw [List.getElem?_eq_none_iff.mpr (by rw [chunks_length];exact hge)] at hi
    contradiction
  rw [chunk_get _ _ _ hj] at hi
  change i ∈ Lanes.indices _ at hi
  obtain ⟨bounds,hbit⟩ := List.mem_filter.mp hi
  have hw : i < b := List.mem_range.mp bounds
  apply h _ hj ⟨i,hw⟩
  rw [Mask.samples]
  exact List.mem_cons.mpr (.inl hbit.symm)

theorem Valid.ordered {packets : List Packet}
    (h : Valid C s p n (Mask.queries packets).length) :
    Aligned C (rows s p n C.k (Mask.queries packets).length) packets := by
  induction packets generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | frame | seed => exact ih h
    | row =>
      simp only [Mask.queries,List.length_cons] at h ⊢
      rw [rows,Aligned]
      let xs' := chunks s p n C.k
      let ys := rows s (p+1) n C.k (Mask.queries xs).length
      have take : (xs'++ys).take C.k=xs' := by
        have e : xs'.length=C.k := chunks_length _ _ _ _
        rw [←e];exact List.take_left
      have drop : (xs'++ys).drop C.k=ys := by
        have e : xs'.length=C.k := chunks_length _ _ _ _
        rw [←e];exact List.drop_left
      rw [take,drop,List.length_append,chunks_length]
      exact ⟨Nat.le_add_right _ _,h.head,ih h.tail⟩

theorem exists_bit {i : Fin b} (h : true ∈ Mask.samples s i p n) :
    ∃ j < n, WMI.GX.Bits.bit (s.mem (word b (p+j))) i = true := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [Mask.samples,List.mem_cons] at h
    rcases h with head|rest
    · exact ⟨0,by omega,head.symm⟩
    · obtain ⟨j,hj,hb⟩ := ih rest
      exact ⟨j+1,by omega,by rw [show p+(j+1)=p+1+j by omega];exact hb⟩

open WMI.GX.Bits
variable {z c da w : ℕ}

def Padding (C : Slots b) (s : State b) (n c w : ℕ) :=
  ∀ j < C.k, ∀ i : Fin b, ∀ l < n,
    bit (s.mem (word b (c+(j*n+l)*(1+2*w)))) i = true → Inside C j i.val

theorem Padding.valid (h : Padding C s n c w)
    (out : ∀ j < C.k*n, t.mem (word b (p+j)) = Cross.Filter.available s z c da w j) :
    Valid C t p n n := by
  intro j hj i hit
  obtain ⟨l,hl,eq⟩ := exists_bit hit
  have less := Nat.mul_le_mul_right n (show j+1 ≤ C.k from hj)
  rw [Nat.succ_mul] at less
  rw [Nat.add_assoc,out _ (by omega),Cross.Filter.available,Cross.Filter.packet,
    Cross.Filter.fold_test,WMI.GX.Net.Lane.Support.live_iff] at eq
  exact h j hj i l hl eq.1.1

end WMI.Search.Splice
