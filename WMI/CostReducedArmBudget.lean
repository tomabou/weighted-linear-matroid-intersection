import WMI.CostReducedArmFirst
import WMI.CostReducedArmWarm

/-! Every physical compact start/refresh operation is linear in the
compact scalar matrix. Constants are fixed after the field and the
two engine exponents, not after the original input count. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.PivotCache WMI.PivotCache.TwinDual
noncomputable section
variable {F : Type} [Field F] {q r k g h : ℕ} {e : F ≃ Fin q} {η : ℝ}

def bootRate (q g h : ℕ) := 500+g+h+6*(72+20*q+4*FieldInit.span q)
def reverseRate (q g h edge : ℕ) := 500+2*g+2*h+edge+2520*q
def exportRate (q g : ℕ) := 120+g+3*(16+7*q)
def armRate (P : Twin.Engines e η g h) :=
  bootRate q g h+reverseRate q g h (PlaceFixed.edge P)
def warmRate (P : Twin.Engines e η g h) :=
  exportRate q g+exportRate q h+armRate P+Rebase.cost q g h+4

omit [Field F] in
theorem firstPlanes_charge (hr : 0<r) (rk : r≤k) :
    firstPlanesTicks q r k g h≤bootRate q g h*(r*k) := by
  have K : 0<k := hr.trans_le rk
  have cols : 0<Seed.cols r k := by unfold Seed.cols;omega
  have h₀ := Mirror.charge (lanes:=1) q hr cols (by decide)
  have h₁ : r*Seed.cols r k≤3*(r*k) := by
    rw [show 3*(r*k)=r*(3*k) by ring]
    apply Nat.mul_le_mul_left
    unfold Seed.cols
    omega
  have h₂ := Nat.mul_le_mul_left (72+20*q+4*FieldInit.span q) h₁
  rw [show (72+20*q+4*FieldInit.span q)*(3*(r*k))=3*((72+20*q+4*FieldInit.span q)*(r*k)) by ring] at h₂
  have h₃ : g+h≤(g+h)*(r*k) := Nat.le_mul_of_pos_right (g+h) (Nat.mul_pos hr K)
  have hrk : k≤r*k := by simpa using Nat.mul_le_mul_right k hr
  have hr' : r≤r*k := by simpa using Nat.mul_le_mul_left r K
  have logk := Nat.log2_le_self (k+2)
  have wide : Seed.cols r k≤3*k := by unfold Seed.cols;omega
  have cost : (28*Seed.cols r k+7)*r=28*(r*Seed.cols r k)+7*r := by ring
  have hu := Nat.mul_pos hr K
  unfold firstPlanesTicks planeTicks PackedBank.dimTicks PackedBank.ticks bootRate
  rw [cost,show 500+g+h=500+(g+h) by omega,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  omega

omit [Field F] in
theorem plane_charge (hr : 0<r) (rk : r≤k) : planeTicks q r k g h≤bootRate q g h*(r*k) := by
  have d := firstPlanes_charge (q:=q) (g:=g) (h:=h) hr rk
  unfold firstPlanesTicks at d
  omega

omit [Field F] in
theorem reverse_charge (hr : 0<r) (rk : r≤k) (edge : ℕ) :
    96+12*Seed.cols r k+Cold.Meta.ticks g h edge+Cold.fee q r k 0 g h 8+1≤
      reverseRate q g h edge*(r*k) := by
  have K : 0<k := hr.trans_le rk
  have H : 0<r*k := Nat.mul_pos hr K
  have hrk : k≤r*k := by simpa using Nat.mul_le_mul_right k hr
  have wide : Seed.cols r k≤3*k := by unfold Seed.cols;omega
  have peak : Cold.fee q r k 0 g h 8 = 16+g+h+129+2*CrossBlock.refreshCharge q r (Seed.cols r k) 0 := by
    unfold Cold.fee;omega
  have rc := CrossBlock.refresh_charge_le (q:=q) (r:=r) (n:=Seed.cols r k) (H:=0) (c:=1)
    (by unfold Seed.cols;rw [pow_zero];omega) (by rw [pow_zero,Nat.one_mul];omega)
  simp only [pow_zero,Nat.mul_one] at rc
  have ord : Seed.cols r k*r ≤ 3*(r*k) := by rw [Nat.mul_comm (Seed.cols r k) r,show 3*(r*k)=r*(3*k) by ring];exact Nat.mul_le_mul_left r wide
  have m := Nat.mul_le_mul_left (420*q) ord
  rw [show (420*q)*(Seed.cols r k*r)=105*q*(2+2*1)*Seed.cols r k*r by ring,
    show (420*q)*(3*(r*k))=1260*q*(r*k) by ring] at m
  norm_num at rc m
  have cst : 2*g+2*h+edge≤(2*g+2*h+edge)*(r*k) := Nat.le_mul_of_pos_right _ H
  rw [peak]
  unfold Cold.Meta.ticks reverseRate
  rw [show 500+2*g+2*h+edge=500+(2*g+2*h+edge) by ring,Nat.add_mul,Nat.add_mul,
    show 2520*q*(r*k)=2*(1260*q*(r*k)) by ring]
  omega

omit [Field F] in
theorem export_charge (hr : 0<r) (rk : r≤k) (side : Bool) :
    ExportGrid.fee q g r k side≤exportRate q g*(r*k) := by
  have K : 0<k := hr.trans_le rk
  have H : 0<r*k := Nat.mul_pos hr K
  have one : r≤r*k := by simpa using Nat.mul_le_mul_left r K
  have c : r*Seed.cols r k≤3*(r*k) := by
    rw [show 3*(r*k)=r*(3*k) by ring]
    apply Nat.mul_le_mul_left
    unfold Seed.cols;omega
  have M := Nat.mul_le_mul_left (16+7*q) c
  rw [show (16+7*q)*(3*(r*k))=3*(16+7*q)*(r*k) by ring] at M
  rw [Nat.add_mul] at M
  have L := Nat.le_mul_of_pos_right g H
  unfold ExportGrid.fee exportRate
  rw [show ((16+7*q)*Seed.cols r k+8)*r=(16+7*q)*(r*Seed.cols r k)+8*r by ring,
    Nat.add_mul,Nat.add_mul]
  rw [show (120+g)*(r*k)=120*(r*k)+g*(r*k) by ring]
  cases side <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem arm_charge (P : Twin.Engines e η g h) (hr : 0<r) (rk : r≤k) :
    armFirstTicks P r k≤armRate P*(r*k) ∧ armWarmTicks P r k≤warmRate P*(r*k) := by
  have f := firstPlanes_charge (q:=q) (g:=g) (h:=h) hr rk
  have p := plane_charge (q:=q) (g:=g) (h:=h) hr rk
  have v := reverse_charge (q:=q) (g:=g) (h:=h) hr rk (PlaceFixed.edge P)
  have l := export_charge (q:=q) (g:=g) hr rk false
  have r := export_charge (q:=q) (g:=h) hr rk true
  constructor
  · unfold armFirstTicks armRate
    rw [Nat.add_mul]
    omega
  · unfold armWarmTicks warmRate armRate
    simp only [Nat.add_mul]
    omega

end
end WMI.Cost.WideOuter.Reduced
