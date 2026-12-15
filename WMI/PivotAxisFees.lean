import WMI.PivotAxisTrials

/-! # Billing the two layouts, warm canonicalization and basis ordering. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable {orig : State b} {C : Calls} {K R : ℝ}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

open WMI.StepTranspose WMI.Packed
variable {ρ σ κ : ℝ} {c : ℕ}

namespace Fare
noncomputable section

theorem mono (D : Dyadic r n H ρ) :
    (1:ℝ) ≤ n ∧ (n:ℝ)≤light r n ρ ∧ (n:ℝ)≤heavy r n ρ ∧
      heavy r n ρ ≤ r*light r n ρ := by
  have h := D.nonneg
  have a : (1:ℝ)≤r := by exact_mod_cast D.pos
  have b : 1≤Real.sqrt r := Real.one_le_sqrt.mpr a
  refine ⟨by exact_mod_cast D.pos.trans_le D.width,
    le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_right (by positivity),?_⟩
  unfold heavy light
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right b (show 0≤(n:ℝ)*r*ρ by positivity)]

theorem cover (D : Dyadic r n H ρ) : (r:ℝ)*r≤2*heavy r n ρ := by
  have n₀ := (mono D).2.2.1
  rcases D.dense with k|k
  · have i : r*r≤2*n := by have := D.width; omega
    have j : (r:ℝ)*r≤2*n := by exact_mod_cast i
    linarith
  · have p : (r:ℝ)≤n := by exact_mod_cast D.width
    have u : (r:ℝ) *r ≤ n*r*ρ := by
      exact (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) k)
    unfold heavy
    linarith only [u,show 0≤(n:ℝ)*r*ρ by positivity, Nat.cast_nonneg (α:=ℝ) n]

def basis (P : Engines e η g h) := (BasisInstall.Boot.setup P).length+162

theorem basis_le (P : Engines e η g h) (D : Dyadic r n H ρ) :
    (BasisInstall.Boot.fixedFee P H r n:ℝ) ≤ basis P*heavy r n ρ := by
  have h := D.width
  have hn := D.pos.trans_le h
  have z : Rows.parts (Seed.cols r n) (2^H)≤3*n :=
    (Rows.parts_le (Nat.two_pow_pos H)).trans (by unfold Seed.cols;omega)
  have c : BasisInstall.Boot.fixedFee P H r n≤
      ((BasisInstall.Boot.setup P).length+128)*n + 17*(r*r) := by
    have a := Nat.le_mul_of_pos_right (BasisInstall.Boot.setup P).length hn
    have m := Nat.log2_le_self r
    unfold BasisInstall.Boot.fixedFee BasisInstall.Boot.fee BasisInstall.fee
      BasisOrder.fee BasisInstall.Boot.publishFee
    nlinarith only [a,m,h,z,hn]
  have a := mul_le_mul_of_nonneg_left (mono D).2.2.1
    (by positivity : (0:ℝ)≤(BasisInstall.Boot.setup P).length+128)
  have b := (Nat.cast_le (α:=ℝ)).mpr c
  unfold basis
  push_cast at b ⊢
  linarith only [a,b,cover D]

def update (P : Engines e η g h) (c Q : ℕ) := SortedStep.updateRate P c Q + basis P

theorem update_le (P : Engines e η g h) (D : Dyadic r n H ρ) (c Q : ℕ) :
    reorderFee P c Q H r n ρ ≤ update P c Q * L r*heavy r n ρ := by
  have a := basis_le P D
  have b := SortedStep.update_rate P c Q D
  have h0 := (mono D).2.2.1
  have z := Nat.cast_nonneg (α:=ℝ) n
  have g := mul_le_mul_of_nonneg_right (L_ge r)
    (mul_nonneg (Nat.cast_nonneg (basis P)) (z.trans h0))
  unfold reorderFee update
  linarith only [a,b,g]

def canonical (P : Engines e η g h) (d Q : ℕ) :=
  2*P.reserve+4*SortedStep.slot P+g+h+Cold.Meta.ticks g h (PlaceFixed.edge P)+
    16*(d+3)+3*(54+3*(Q+4))+650

theorem core_le (P : Engines e η g h) (d Q : ℕ) (hr : 0<r) (hn : r≤n) :
    Packet.startCost P r n d H Q ≤
      (Packet.setupRate q g h Q+Rebase.cost q g h)*(r*n)+canonical P d Q*n+
      2*ColumnRecode.debit q H r (Seed.cols r n) := by
  have pos := hr.trans_le hn
  have height := SortedStep.height_fee Q pos
  have w : logUnit n≤4*n := by unfold logUnit; have := Nat.log2_le_self (n+2); omega
  have top : (First.top r n d).log2≤(d+3)*(4*n) :=
    (Nat.le_succ _).trans ((Trace.lengthBits_le hn).trans (Nat.mul_le_mul_left _ w))
  have j : Recode.Place.exponent P=SortedStep.slot P := rfl
  have cn := Nat.le_mul_of_pos_right
    (2*P.reserve+4*SortedStep.slot P+g+h+Cold.Meta.ticks g h (PlaceFixed.edge P)+575) pos
  unfold Packet.startCost Packet.charge Packet.backFee Recode.Place.fixedFee Detect.steps
    Packet.configFee canonical
  rw [j]
  have col : Seed.cols r n≤3*n := by unfold Seed.cols;omega
  linarith only [cn,top,height,col,pos]

def initial (P : Engines e η g h) (d Q : ℕ) : ℝ :=
  Packet.setupRate q g h Q+Rebase.cost q g h+(canonical P d Q:ℝ)+
    2*(114+224*q)*16+basis P

theorem initial_le (P : Engines e η g h) (D : Dyadic r n H ρ) (d Q : ℕ) :
    (Packet.makeCost P r n d H Q:ℝ) ≤ initial P d Q * L r * (r*light r n ρ) := by
  obtain ⟨hn,hl,hh,dominates⟩ := mono D
  have f := L_ge r
  have A : L r*heavy r n ρ≤L r*(r*light r n ρ) :=
    mul_le_mul_of_nonneg_left dominates (by linarith)
  have B := (Nat.cast_le (α:=ℝ)).mpr (core_le (H:=H) P d Q D.pos D.width)
  have T := SortedStep.transpose_cost D q
  have r0 := Nat.cast_nonneg (α:=ℝ) r
  have rn : (r:ℝ)*n≤L r*(r*light r n ρ) :=
    (mul_le_mul_of_nonneg_left hl r0).trans
      (le_mul_of_one_le_left (mul_nonneg r0 (by linarith)) f)
  have C := mul_le_mul_of_nonneg_left rn
    (show (0:ℝ)≤Packet.setupRate q g h Q+Rebase.cost q g h by positivity)
  have v := (SortedStep.fill D).trans A
  have E := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) (canonical P d Q))
  have G := mul_le_mul_of_nonneg_left A (show 0≤(114+224*(q:ℝ))*16 by positivity)
  have J := mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (by linarith : 0≤heavy r n ρ) f).trans A)
    (Nat.cast_nonneg (α:=ℝ) (basis P))
  unfold initial Packet.makeCost
  push_cast at B ⊢
  linarith only [B,C,T,E,G,J,basis_le P D]

end
end Fare

end Axis
end WMI.PivotCache.Rebase.Register
