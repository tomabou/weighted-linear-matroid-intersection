import WMI.CostReducedEchoReady
import WMI.CostReducedCloseFee
import WMI.CostReducedHeavyFee
import WMI.GXEchoFees

/-! The original word length is charged only at actual scalar repair.
Both the cold mirror order and the retained Stage re-sort are
quadratic in the true compact dictionary width. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
noncomputable section

variable {F : Type} [Field F] {q b r k g h y j : ℕ} {e : F ≃ Fin q} {η : ℝ}
variable {B : Twin.Engines e η g h}

def resetC (B : Twin.Engines e η g h) (y j : ℕ) := B.reserve+y+j+120

theorem reset_le (B : Twin.Engines e η g h) (r k y j : ℕ) (mode : Mode) :
    cost B.reserve y j mode+ResetMask.length r (k+r) ≤ resetC B y j*w r k := by
  have pos : 0<w r k := by unfold w;omega
  have h₀ := Nat.le_mul_of_pos_right (B.reserve+y+j+100) pos
  have c : (Register.update mode).length≤20 := by cases mode <;> decide
  have d : Register.layout.length=6 := rfl
  unfold Register.cost ResetMask.length resetC
  rw [show (B.reserve+y+j+120)*w r k=20*w r k+(B.reserve+y+j+100)*w r k by ring]
  unfold w at *
  omega

noncomputable def startC (B : Twin.Engines e η g h) (y j : ℕ) :=
  (B.reserve+11+2*resetC B y j+Generic.Echo.orderConstant B : ℕ)

theorem echo_start_le (B : Twin.Engines e η g h) (r k y j : ℕ) :
    echoStart B r k y j≤startC B y j * (w r k:ℝ)^2 := by
  have p : 1≤w r k := by unfold w;omega
  have w₂ : w r k≤w r k^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ p
  have R : B.reserve+11≤(B.reserve+11)*w r k^2 := Nat.le_mul_of_pos_right _ (p.trans w₂)
  have F := (reset_le B r k y j .boot).trans (Nat.mul_le_mul_left _ w₂)
  have S := Register.Generic.Echo.sort_le B r k
  unfold startC echoStart
  rw [absolute_setup (A:=(Register.Generic.Echo.sortFee B r k:ℝ))]
  have C : B.reserve+11+2*(cost B.reserve y j .boot+ResetMask.length r (k+r))+
      Register.Generic.Echo.sortFee B r k ≤
      (B.reserve+11+2*resetC B y j+Register.Generic.Echo.orderConstant B)*w r k^2 := by
    have S' : Register.Generic.Echo.sortFee B r k≤Register.Generic.Echo.orderConstant B*w r k^2 := S
    calc
      _ ≤ (B.reserve+11)*w r k^2+2*(resetC B y j*w r k^2)+
          Register.Generic.Echo.orderConstant B*w r k^2 :=
        Nat.add_le_add (Nat.add_le_add R (Nat.mul_le_mul_left 2 F)) S'
      _ = _ := by ring
  exact_mod_cast C

noncomputable def restartC (B : Twin.Engines e η g h) (y j : ℕ) :=
  fullC B+(56+3+resetC B y j+Generic.Echo.recodeConstant B+Generic.Echo.orderConstant B+
    2*Generic.fixed q (e 0).val B.reserve:ℕ)

theorem echo_restart_le (B : Twin.Engines e η g h) (hr : 0<r) (rk : r≤k)
    (ηb : η≤1) (width : logUnit r≤b) :
    echoReload B r k b y j ≤ restartC B y j * (w r k:ℝ)^3 * (b+1:ℕ) := by
  have W : (1:ℝ)≤w r k := by exact_mod_cast (show 1≤w r k by unfold w;omega)
  have C : (1:ℝ)≤(w r k:ℝ)^3 := one_le_pow₀ W
  have D : (0:ℝ)≤w r k := by positivity
  have wb : (1:ℝ)≤(b+1:ℕ) := by exact_mod_cast (Nat.le_add_left 1 b)
  let X := (w r k:ℝ)^3 * (b+1:ℕ)
  have x₁ : 1≤X := one_le_mul_of_one_le_of_one_le C wb
  have linear : (w r k:ℝ)≤X := by
    calc
      _ = (w r k:ℝ)^1 := by rw [pow_one]
      _ ≤ (w r k:ℝ)^3 := pow_le_pow_right₀ W (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) wb
  have quad : (w r k:ℝ)^2≤X :=
    (pow_le_pow_right₀ W (by decide)).trans (le_mul_of_one_le_right (by positivity) wb)
  have cube : (w r k:ℝ)^3≤X := le_mul_of_one_le_right (by positivity) wb
  have d₀ : 0≤fullC B := by
    have h₀ := B.pos false
    have h₁ := B.pos true
    unfold fullC
    positivity
  have h₀ : boundaryFee B r k 0 8≤56+(fullC B)*X := by
    have H := flush_le (k:=k) B hr ηb
    have Z := mul_le_mul_of_nonneg_left cube d₀
    unfold boundaryFee forceFee Resident.fullFee at *
    push_cast
    linarith only [H,Z,Nat.cast_nonneg (α:=ℝ) (ReverseMirror.rebuildFee q h r (Seed.cols r k) 0)]
  have h₁ : ((cost B.reserve y j .miss+ResetMask.length r (k+r):ℕ):ℝ) ≤ (resetC B y j:ℝ)*X :=
    (show ((cost B.reserve y j .miss+ResetMask.length r (k+r):ℕ):ℝ)≤(resetC B y j:ℝ)*w r k by
        exact_mod_cast reset_le B r k y j .miss).trans
      (mul_le_mul_of_nonneg_left linear (by positivity))
  have h₂ : ((Register.Generic.arrangeCost B r k:ℕ):ℝ) ≤ (Register.Generic.Echo.recodeConstant B:ℝ)*X :=
    (show (Register.Generic.arrangeCost B r k:ℝ)≤(Register.Generic.Echo.recodeConstant B:ℝ)*(w r k:ℝ)^2 by
        exact_mod_cast Register.Generic.Echo.arrange_le B hr rk).trans
      (mul_le_mul_of_nonneg_left quad (by positivity))
  have h₃ : ((Register.Generic.Echo.sortFee B r k:ℕ):ℝ) ≤ (Register.Generic.Echo.orderConstant B:ℝ)*X :=
    (show (Register.Generic.Echo.sortFee B r k:ℝ)≤(Register.Generic.Echo.orderConstant B:ℝ)*(w r k:ℝ)^2 by
        exact_mod_cast Register.Generic.Echo.sort_le B r k).trans
      (mul_le_mul_of_nonneg_left quad (by positivity))
  have ab : ((logUnit r+b:ℕ):ℝ)≤2*(b+1:ℕ) := by exact_mod_cast (show logUnit r+b≤2*(b+1) by omega)
  have rc : ((k*r:ℕ):ℝ)≤(w r k:ℝ)^2 := by
    exact_mod_cast (show k*r≤(w r k)^2 by rw [pow_two];exact Nat.mul_le_mul (by unfold w;omega) (by unfold w;omega))
  have h₄ : ((Generic.fixed q (e 0).val B.reserve*(logUnit r+b)*(k*r):ℕ):ℝ)≤
      2*(Generic.fixed q (e 0).val B.reserve:ℝ)*X := by
    have t := mul_le_mul ab rc (by positivity) (by positivity)
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ W (by decide : 2≤3))
      (by positivity : 0≤(2:ℝ)*(b+1:ℕ))
    have cast := mul_le_mul_of_nonneg_left (t.trans v)
      (Nat.cast_nonneg (α:=ℝ) (Generic.fixed q (e 0).val B.reserve))
    unfold X
    convert cast using 1 <;> push_cast <;> ring
  have p : (56:ℝ)+3≤(56+3:ℝ)*X := le_mul_of_one_le_right (by norm_num) x₁
  rw [mul_assoc]
  change echoReload B r k b y j≤restartC B y j*X
  unfold echoReload restartC Generic.reload
  push_cast at h₀ h₁ h₄ ⊢
  linarith only [h₀,h₁,h₂,h₃,h₄,p]

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

