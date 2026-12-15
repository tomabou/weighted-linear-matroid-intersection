import WMI.SearchPricePhysicalLedger
import WMI.GXPreflightRunAll

/-! The last startup constants are obtained from the actual two
hardware prologues, field-pointer initialization and 28-instruction
epilogue. The whole fixed preflight is priced without free metadata. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.PivotCache.Rebase.Register WMI.Search WMI.GX.Net
open WMI.PivotCache.Twin (Engines)
open WMI.Search.Build.Rebase.DynamicLayout
noncomputable section
variable {F : Type} [Field F] {q r n N b cw Q g j w T : ℕ}
variable {e : F ≃ Fin q} {η ρ : ℝ} {P : Engines e η g j}

def setupExtra (P : Engines e η g j) (w r b : ℕ) :=
  2*(geoTicks r b w+3)+Band.Clinic.fieldsFee P+28

def measuredPre (P : Engines e η g j) (w r n : ℕ)
    (G : Grid b) (d T Lanes : ℕ) (first : Bool→ℕ→ℕ) :=
  Preflight.cost P w r n b+Band.Clinic.phaseCost r n (Cuts.total r)+navClock r G d T Lanes first+28

theorem measuredPre_eq (P : Engines e η g j) (w r n : ℕ)
    (G : Grid b) (d T Lanes : ℕ) (first : Bool→ℕ→ℕ) :
    measuredPre P w r n G d T Lanes first=
      Preflight.bill r n b+Band.Clinic.phaseCost r n (Cuts.total r)+navClock r G d T Lanes first+
        setupExtra P w r b := by unfold measuredPre setupExtra Preflight.cost;ring

private theorem setup_linear (P : Engines e η g j) :
    setupExtra P w r b≤16*b+56*r+(300+4*w+Band.Clinic.fieldsFee P) := by
  have a := Nat.log2_le_self (2*r)
  have b' := Nat.log2_le_self (5*r+1)
  have c := Nat.log2_le_self (b-1)
  unfold setupExtra geoTicks shapeTicks
  omega

def ordinaryStartup (P : Engines e η g j) (w cw Q : ℕ) :=
  16*wordRank cw Q+56+300+4*w+Band.Clinic.fieldsFee P

def compactStartup (P : Engines e η g j) (w cw : ℕ) :=
  16*cw+56+300+4*w+Band.Clinic.fieldsFee P

private theorem startup_rank (P : Engines e η g j) (hr : 0<r) (hn : r≤n)
    (mode : Full.Mode n r Q) (bits : b≤wordBits cw n) :
    setupExtra P w r b≤ordinaryStartup P w cw Q*(logUnit r)^2*n := by
  have B := Nat.mul_le_mul_left 16 (ordinary_bits hr hn mode bits)
  have z := setup_linear (w:=w) (r:=r) (b:=b) P
  have ℓ : 0<logUnit r := by unfold logUnit;omega
  have F : 1≤(logUnit r)^2 := Nat.pow_pos ℓ
  have Fn : 1≤n := hr.trans_le hn
  have l : setupExtra P w r b≤ordinaryStartup P w cw Q*n := by
    have p := Nat.mul_le_mul_left (16*wordRank cw Q) hn
    have x := Nat.mul_le_mul_left 56 hn
    have y := Nat.mul_le_mul_left (300+4*w+Band.Clinic.fieldsFee P) Fn
    rw [Nat.mul_one] at y
    rw [←Nat.mul_assoc] at B
    unfold ordinaryStartup
    nlinarith only [B,z,p,x,y]
  have W := Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right (ordinaryStartup P w cw Q) F)
  exact l.trans W

private theorem startup_ambient (P : Engines e η g j) (hr : 0<r) (hn : r≤n) (bits : b≤wordBits cw N) :
    setupExtra P w r b≤compactStartup P w cw*(logUnit N)^2*n := by
  have L0 : 1≤logUnit N := by unfold logUnit;omega
  have X0 : 1≤(logUnit N)^2*n := Nat.mul_pos (Nat.pow_pos L0) (hr.trans_le hn)
  have LR : logUnit N≤(logUnit N)^2*n := by
    rw [pow_two]
    exact (Nat.le_mul_of_pos_right _ L0).trans (Nat.le_mul_of_pos_right _ (hr.trans_le hn))
  have NR : r≤(logUnit N)^2*n := hn.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos L0))
  have BW : b≤cw*logUnit N := bits
  have B : 16*b≤16*cw*logUnit N := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 16 BW
  have p := Nat.mul_le_mul_left (16*cw) LR
  have x := Nat.mul_le_mul_left 56 NR
  have y := Nat.mul_le_mul_left (300+4*w+Band.Clinic.fieldsFee P) X0
  rw [Nat.mul_one] at y
  have z := setup_linear (w:=w) (r:=r) (b:=b) P
  unfold compactStartup
  rw [Nat.mul_assoc]
  nlinarith only [B,z,p,x,y]

theorem measuredPre_ordinary (P : Engines e η g j) (w : ℕ)
    (G : Grid b) (d T Lanes : ℕ) (first : Bool→ℕ→ℕ)
    (hi : G.height=Cuts.height r) (hr : 0<r) (hn : r≤n) (lanes : 0<Lanes)
    (ordered : Monotone G.cut) (anti : ∀ side, Antitone (first side))
    (span : ∀ (side : Bool), first side (G.cut 0)-first side (G.cut (2^G.height)) ≤
      (if side then r else n+2*r))
    (bits : b≤wordBits cw n) (mode : Full.Mode n r Q) (hρ : 0≤ρ) :
    (measuredPre P w r n G d T Lanes first:ℝ)≤
      totalPreFactor cw T (ordinaryStartup P w cw Q)*L r^3*light r n ρ :=
  preflight_executed G d T Lanes first hi hr hn lanes ordered anti span bits hρ
    (measuredPre_eq P w r n G d T Lanes first).le (startup_rank P hr hn mode bits)

theorem measuredPre_compact (P : Engines e η g j) (w : ℕ)
    (G : Grid b) (d T Lanes : ℕ) (first : Bool→ℕ→ℕ)
    (hi : G.height=Cuts.height r) (hr : 0<r) (hn : r≤n) (hN : n≤N) (kcap : n≤r^2)
    (lanes : 0<Lanes) (ordered : Monotone G.cut) (anti : ∀ side, Antitone (first side))
    (span : ∀ (side : Bool), first side (G.cut 0)-first side (G.cut (2^G.height)) ≤
      (if side then r else n+2*r))
    (bits : b≤wordBits cw N) :
    (measuredPre P w r n G d T Lanes first:ℝ)≤
      totalPreFactor cw T (compactStartup P w cw)*(r:ℝ)^4*L N^3 :=
  compact_preflight_ambient G d T Lanes first hi hr hn hN kcap lanes ordered anti span bits
    (measuredPre_eq P w r n G d T Lanes first).le (startup_ambient P hr hn bits)

def headerCeiling (T r n : ℕ) := (1800+4*T)*n*(logUnit r)^2

/-- The state's header loop is billed by the uniform certified maximum
already returned by the native builder. -/
def canonicalPre (P : Engines e η g j) (w r n b T : ℕ) :=
  Preflight.cost P w r n b+(phaseClock r n+headerCeiling T r n)+28

theorem canonicalPre_eq (P : Engines e η g j) (w r n b T : ℕ) :
    canonicalPre P w r n b T=
      Preflight.bill r n b+phaseClock r n+headerCeiling T r n+setupExtra P w r b := by
  unfold canonicalPre setupExtra Preflight.cost
  ring

theorem headerCeiling_real (T r n : ℕ) :
    (headerCeiling T r n:ℝ)=headerFactor T*L r^2*n := by
  unfold headerCeiling headerFactor L
  push_cast
  ring

theorem canonicalPre_ordinary (P : Engines e η g j) (w T : ℕ)
    (hr : 0<r) (hn : r≤n) (bits : b≤wordBits cw n) (mode : Full.Mode n r Q) (hρ : 0≤ρ) :
    (canonicalPre P w r n b T:ℝ)≤totalPreFactor cw T (ordinaryStartup P w cw Q)*L r^3*light r n ρ :=
  preflight_total hr hn bits hρ (canonicalPre_eq P w r n b T).le le_rfl
    (headerCeiling_real T r n).le (startup_rank P hr hn mode bits)

theorem canonicalPre_compact (P : Engines e η g j) (w T : ℕ)
    (hr : 0<r) (hn : r≤n) (hN : n≤N) (hk : n≤r^2) (bits : b≤wordBits cw N) :
    (canonicalPre P w r n b T:ℝ)≤
      totalPreFactor cw T (compactStartup P w cw)*(r:ℝ)^4*L N^3 := by
  let z := Preflight.bill r n b+phaseClock r n+headerCeiling T r n
  have A := compact_preflight_total (ticks:=z) (prep:=0) (startup:=0)
    hr hn hN bits (by unfold z;omega) le_rfl (headerCeiling_real T r n).le (by omega)
  have E : (setupExtra P w r b:ℝ)≤compactStartup P w cw*L N^2*n := by
    unfold L
    exact_mod_cast startup_ambient P hr hn bits
  have J : (canonicalPre P w r n b T:ℝ)≤totalPreFactor cw T (compactStartup P w cw)*L N^2*n := by
    rw [canonicalPre_eq]
    change ((z+setupExtra P w r b:ℕ):ℝ)≤_
    push_cast
    unfold totalPreFactor at A ⊢
    push_cast at A ⊢
    linarith only [A,E]
  have r₁ : (1:ℝ)≤r := by exact_mod_cast hr
  have cap : (n:ℝ)≤(r:ℝ)^4 := by
    refine (show (n:ℝ)≤(r:ℝ)^2 by exact_mod_cast hk).trans ?_
    rw [show (r:ℝ)^4=(r:ℝ)^2*(r:ℝ)^2 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ r₁)
  have ℓ := L_pos N
  have L3 : L N^2≤L N^3 := by rw [pow_succ];exact le_mul_of_one_le_right (by positivity) (L_ge N)
  have z0 : 0≤totalPreFactor cw T (compactStartup P w cw) := by
    unfold totalPreFactor preflightFactor headerFactor
    positivity
  refine J.trans ?_
  rw [mul_right_comm (totalPreFactor cw T (compactStartup P w cw))]
  gcongr

end
end WMI.Search.Build.TrialRate
