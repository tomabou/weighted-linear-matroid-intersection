import WMI.PivotMaybeFlush

/-! # Exactly charging the runtime full-buffer branch
Link the Boolean used in the compiled guard to the Euclidean quotient
and remainder of the number of executed pivots since a boundary reset.
-/
namespace WMI.PivotCache.Bank
open WMI.Cost

structure Counter (cap pivots full live : ℕ) : Prop where
  rem_lt : live<cap
  exact_count : pivots=full*cap+live

theorem Counter.empty {cap : ℕ} (h : 0<cap) : Counter cap 0 0 0 :=
  ⟨h,by simp⟩

def fires (cap live : ℕ) := if live+1=cap then 1 else 0
def residue (cap live : ℕ) := if live+1=cap then 0 else live+1

theorem Counter.advance {cap pivots full live : ℕ} (H : Counter cap pivots full live) :
    Counter cap (pivots+1) (full+fires cap live) (residue cap live) := by
  obtain ⟨hlt,h⟩ := H
  unfold fires residue
  by_cases hE : live+1=cap
  · rw [ite_eq_left hE,ite_eq_left hE]
    exact ⟨by omega,by rw [Nat.add_mul,Nat.one_mul]; omega⟩
  · rw [ite_eq_right hE,ite_eq_right hE]
    exact ⟨by omega,by simpa [Nat.add_assoc] using congrArg (fun x : ℕ => x+1) h⟩

theorem Counter.div {cap pivots full live : ℕ} (H : Counter cap pivots full live) :
    pivots/cap=full := by
  have hp : 0<cap := Nat.zero_lt_of_lt H.rem_lt
  rw [H.exact_count,Nat.mul_comm full cap,Nat.mul_add_div hp,Nat.div_eq_of_lt H.rem_lt,Nat.add_zero]

theorem Counter.mod {cap pivots full live : ℕ} (H : Counter cap pivots full live) :
    pivots%cap=live := by
  rw [H.exact_count,Nat.mul_comm full cap,Nat.mul_add_mod,Nat.mod_eq_of_lt H.rem_lt]

variable {F : Type} [Field F] {r n : ℕ} {C : Cache F r n}

theorem pushed_count (i : Fin r) (j : Fin n) :
    (afterLimit (C.push (C.prepare i j))).history.length = residue (blockSize r) C.history.length := by
  unfold afterLimit residue
  simp only [Cache.push,List.length_append,List.length_singleton]
  split
  · exact Cache.flush_length _
  · simp

theorem pushed_fires (i : Fin r) (j : Fin n) :
    (if (C.push (C.prepare i j)).history.length=blockSize r then 1 else 0) =
      fires (blockSize r) C.history.length := by
  simp [fires,Cache.push]

theorem Counter.pivot {pivots full : ℕ} (H : Counter (blockSize r) pivots full C.history.length)
    (i : Fin r) (j : Fin n) :
    Counter (blockSize r) (pivots+1)
      (full+(if (C.push (C.prepare i j)).history.length=blockSize r then 1 else 0))
      (afterLimit (C.push (C.prepare i j))).history.length := by
  rw [pushed_fires,pushed_count]
  exact H.advance

end WMI.PivotCache.Bank

