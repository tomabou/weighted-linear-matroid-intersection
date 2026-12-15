import WMI.GXRankProgram
import WMI.CostPriorityWidth

/-!
# Eight radix passes suffice for *all* adjusted priorities

For S = w+r distinct ordinary and singleton tags, we retain 2S
records. The maximum clock including the final failed receipt is
≤ 24 S². The distance and the tie-breaking clock are multiplied;
bounding them separately is not sufficient.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.RAM WMI.Search WMI.Cost WMI.Cost.Radix

variable {r w D : ℕ}

theorem radix_range (hr : 0 < r) (hd : D ≤ 5*r) :
    (D+1)*(priorityMax r w+eventMax r w+1) ≤ (base (2*(w+r)))^8 := by
  let y := w+r
  have hp : 1 ≤ y := by unfold y;omega
  have h₁ : D+1 ≤ 6*y := by unfold y;omega
  have h₂ : priorityMax r w+eventMax r w+1 ≤ 24*y^2 := by
    have e : eventMax r w + 1 ≤ 11*y := by unfold eventMax y;omega
    have hh := Nat.mul_le_mul (show r+1 ≤ 2*y by unfold y;omega) e
    unfold priorityMax
    change 2*y + _ + _ + 1 ≤ 24*y^2
    nlinarith
  have cut : y^3 ≤ y^8 := Nat.pow_le_pow_right hp (by decide)
  refine (Nat.mul_le_mul h₁ h₂).trans (le_trans ?_ (Nat.pow_le_pow_left (base_gt (2*y)).le 8))
  rw [Nat.mul_pow]
  nlinarith

variable {E K F₀ F₁ : Type} [Field K] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} [DecidableEq E] [DecidableEq K] [Fintype E]
  {u z : Stage c F₀ F₁} {es : List Event} {cap : ℕ}

omit [Fintype E] in
theorem adjusted_range (hr : 0 < r) (run : u.dispatch = some (cap,es))
    (hd : D ≤ 5*r) (h : u.ClockEnvelope u.q.labels.length) :
    (D+1)*(u.q.top+es.length+1) ≤ (base (2*(u.q.labels.length+r)))^8 :=
  (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add h.bound (receipt_size run hr)) 1)).trans
    (radix_range hr hd)

theorem Restart.clipped (miss : u.Restart z cap es) {M b : ℕ}
    (hu : u.Small M) (fit : 2*(M+1+5*r) < 2^b) :
    (∀ e, Signed.Fits b (z.x e)) ∧ (∀ e, Signed.Fits b (-(z.y e))) := by
  have small := miss.small hu
  obtain ⟨_,_,D,_,lim,_,_,_,delta,_⟩ := miss
  constructor <;> intro e
  · have := (small e).1
    unfold Signed.Fits
    omega
  · have := (small e).2
    rw [Signed.Fits,Int.natAbs_neg]
    omega

end WMI.GX.Net.Priority.Stage
