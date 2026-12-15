import WMI.PivotReverseMirrorBoot

/-! Word-clock envelope for the mirror additions over one full scale.
Every actual reset or Step build is counted once among the existing
full-event ledger, and individual append clocks stay linear in r. -/
namespace WMI.PivotCache.ReverseMirror.Place
open WMI.RAM WMI.Packed WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines)
variable {F : Type} [Field F] {q r n H g h : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h}

def upkeepConst (P : Engines e η g h) := setupFee P+2*h+95+7*q
def resetConst (P : Engines e η g h) := setupFee P+6*(2*h+121+434*q)

theorem per_scale (P : Engines e η g h) {S : Scale r n} {A : Paths r} (B : Buffers S A)
    (hL : 2^H≤n) (hW : ((2:ℕ)^H:ℝ)≤Real.sqrt r) (hR : r≤n) :
    ((A.pivots:ℝ)*syncFee P r+
      (B.fullEvents:ℝ)*(bootFee P r n H+rebuildFee q h r (cols r n) H))*((2:ℕ)^H:ℝ)≤
      (12*(upkeepConst P:ℝ)+33*(resetConst P:ℝ))*
       n*r*Real.sqrt r*logCharge r*(H+1) := by
  have hr := S.rankPos
  have sq : Real.sqrt r≤r := by
    have z := Real.one_le_sqrt.mpr (by exact_mod_cast hr : (1:ℝ)≤r)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r)]
  have hs : 2^H≤r := by exact_mod_cast hW.trans sq
  have A₁ : (syncFee P r:ℝ)≤(upkeepConst P:ℝ)*n := by
    have a := (normal_rate P hr).trans (Nat.mul_le_mul_left _ hR)
    exact_mod_cast (show syncFee P r≤upkeepConst P*n by unfold upkeepConst;omega)
  have B₀ := reset_rate P hr hL hs hR
  have b₁ : bootFee P r n H≤setupFee P+rebuildFee q h r (cols r n) H := by
    unfold bootFee rebuildFee;omega
  have h₁ := Nat.mul_le_mul_left (setupFee P) (hL.trans (Nat.le_mul_of_pos_right n hr))
  have h₂ : setupFee P*n*r≤setupFee P*n*r*(H+1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos H)
  have B₁ : ((bootFee P r n H+rebuildFee q h r (cols r n) H:ℕ):ℝ)*((2:ℕ)^H:ℝ)≤
      (resetConst P:ℝ)*n*r*(H+1) := by
    have E : (bootFee P r n H+rebuildFee q h r (cols r n) H)*2^H≤
        resetConst P*n*r*(H+1) := by
      have f := Nat.mul_le_mul_right (2^H) b₁
      rw [Nat.add_mul] at f
      rw [show resetConst P*n*r*(H+1)=setupFee P*n*r*(H+1)+
        2*(3*(2*h+121+14*q+420*q)*n*r*(H+1)) by unfold resetConst;ring]
      rw [Nat.add_mul]
      have h₁' : setupFee P*2^H≤setupFee P*n*r := by simpa only [Nat.mul_assoc] using h₁
      omega
    exact_mod_cast E
  have P₀ : (A.pivots:ℝ)≤12*r*logCharge r := A.pivots_le
  have P₁ := B.full_bound
  have lpos : 0≤logCharge r := by have := logCharge_ge r;linarith
  have hP : (A.pivots:ℝ)*syncFee P r*((2:ℕ)^H:ℝ)≤
      (12*r*logCharge r)*((upkeepConst P:ℝ)*n)*Real.sqrt r := by gcongr
  have hF : (B.fullEvents:ℝ)*(((bootFee P r n H+rebuildFee q h r (cols r n) H:ℕ):ℝ)*((2:ℕ)^H:ℝ))≤
      (33*Real.sqrt r*logCharge r)*((resetConst P:ℝ)*n*r*(H+1)) :=
    mul_le_mul P₁ B₁ (by positivity) (by positivity)
  have T : (12*r*logCharge r)*((upkeepConst P:ℝ)*n)*Real.sqrt r≤
      (12*r*logCharge r)*((upkeepConst P:ℝ)*n)*Real.sqrt r*(H+1) := by
    exact le_mul_of_one_le_right (by positivity) (by have f := Nat.cast_nonneg (α := ℝ) H; linarith)
  calc
    _ = (A.pivots:ℝ)*syncFee P r*((2:ℕ)^H:ℝ)+
        (B.fullEvents:ℝ)*(((bootFee P r n H+rebuildFee q h r (cols r n) H:ℕ):ℝ)*((2:ℕ)^H:ℝ)) := by push_cast;ring
    _ ≤ _ := (add_le_add (hP.trans T) hF).trans (by ring_nf; exact le_rfl)

end WMI.PivotCache.ReverseMirror.Place
