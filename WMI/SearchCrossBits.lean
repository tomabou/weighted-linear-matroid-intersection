import WMI.SearchCrossRows

/-! # At most one enumerated lane per physical target -/
namespace WMI.Search.Cross
open WMI.RAM WMI.Search.Lanes

variable {b n p a k q d u : ℕ} {s t y : State b} {xs ys : List ℕ}

def count (flags : List Bool) := (flags.map Bool.toNat).sum

theorem single (seen : Bool) (flags : List Bool) :
    count (Mask.hits seen flags) + seen.toNat ≤ 1 := by
  induction flags generalizing seen with
  | nil => cases seen <;> decide
  | cons f fs ih =>
    rw [Mask.hits]
    change (f && !seen).toNat + count (Mask.hits (f || seen) fs) + _ ≤ _
    specialize ih (f || seen)
    cases f <;> cases seen <;> simp at ih ⊢ <;> omega

theorem indices_length (x : Word b) :
    (indices x).length = ((List.finRange b).map (fun i => (x.val.testBit i.val).toNat)).sum := by
  have eq : (List.finRange b).map Fin.val = List.range b := by
    apply List.ext_getElem
    · simp
    · intros;simp
  rw [indices,← eq]
  generalize List.finRange b = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.filter_cons,List.sum_cons]
    cases x.val.testBit i.val <;> simp [ih,Nat.add_comm]

theorem bits_append (x y : Parts) : bits (x++y) = bits x + bits y := by simp [bits]
theorem bits_cons (x : List ℕ) (y : Parts) : bits (x::y) = x.length + bits y := rfl

theorem bits_stripe (s : State b) (p n k q : ℕ) :
    bits (rows s p n (k+1) q) =
      ((List.finRange b).map fun i => count (Mask.samples s i p q)).sum +
        bits (rows s (p+n) n k q) := by
  induction q generalizing p with
  | zero => simp [rows,Mask.samples,count]
  | succ q ih =>
    have step (i : Fin b) : count (Mask.samples s i p (q+1)) =
        ((s.mem (word b p)).val.testBit i.val).toNat + count (Mask.samples s i (p+1) q) := rfl
    rw [rows,rows,bits_append,bits_append,chunks,bits_cons,indices_length,ih,
      show p+1+n = p+n+1 by omega]
    simp only [step,List.sum_map_add]
    omega

def Limited (s : State b) (p n k : ℕ) :=
  ∀ j < k, ∀ i : Fin b, count (Mask.samples s i (p+j*n) n) ≤ 1

theorem bits_le (h : Limited s p n k) : bits (rows s p n k n) ≤ k*b := by
  induction k generalizing p with
  | zero =>
    have : rows s p n 0 n = [] := List.eq_nil_of_length_eq_zero (by rw [rows_length,Nat.mul_zero])
    rw [this,Nat.zero_mul];exact Nat.le_refl _
  | succ k ih =>
    have head : ((List.finRange b).map fun i => count (Mask.samples s i p n)).sum ≤ b := by
      have h1 := List.sum_le_length_nsmul
        ((List.finRange b).map fun i => count (Mask.samples s i p n)) 1 (by
          intro x hx
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
          simpa using h 0 (by omega) i)
      simpa using h1
    have tail : Limited s (p+n) n k := by
      intro j hj i
      rw [show p+n+j*n = p+(j+1)*n by rw [Nat.succ_mul]; omega]
      exact h _ (by omega) i
    rw [bits_stripe,Nat.succ_mul]
    have := ih tail
    omega

theorem limited {x : State b} (out : ∀ j < k, ∀ i : Fin b,
    Mask.samples x i (p+j*n) n = Mask.hits false (Mask.samples s i (p+j*n) n)) :
    Limited x p n k := by
  intro j hj i
  rw [out _ hj]
  exact single false _

end WMI.Search.Cross
