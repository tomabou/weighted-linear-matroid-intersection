import WMI.SearchPriceCompactRate
import WMI.SearchNavPanelBudget
import WMI.SearchClinicPhase

/-! Charge the actual two physical stripe widths at each internal
separator, not a constant cost per panel. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.PivotCache.Rebase.Register
open WMI.Search WMI.GX.Net WMI.Packed WMI.PivotCache
noncomputable section
variable {r n N b cw T startup ticks prep seek header : ℕ} {ρ : ℝ}

def headerFactor (T : ℕ) : ℝ := 1800+4*(T:ℝ)
def totalPreFactor (cw T startup : ℕ) : ℝ :=
  preflightFactor cw 0+headerFactor T+40000+startup
def phaseClock (r n : ℕ) : ℕ := 1024*Seed.cols r n*(Lane.planes r+1)

def navClock (r : ℕ) (G : Grid b) (d T L : ℕ) (first : Bool→ℕ→ℕ) : ℕ :=
  (14*G.height+12)*(2^G.height-1)+
    Nav.Sweep.bill (Nav.Sweep.stripeFee G d T (Lane.planes r) L first) 1 (2^G.height-1)+4

private theorem planes_rank (r : ℕ) : (Lane.planes r:ℝ)+1≤13*L r := by
  have p : (Lane.planes r:ℝ)≤2*((r+2).log2:ℝ)+10 := by exact_mod_cast Lane.planes_le r
  unfold L logUnit
  push_cast
  have z : (0:ℝ)≤(r+2).log2 := by positivity
  linarith only [p,z]

theorem native_header_charge (G : Grid b) (d T Lanes : ℕ) (first : Bool→ℕ→ℕ)
    (hi : G.height=Cuts.height r) (hr : 0<r) (hn : r≤n) (lanes : 0<Lanes)
    (ordered : Monotone G.cut) (anti : ∀ side, Antitone (first side))
    (span : ∀ (side : Bool), first side (G.cut 0)-first side (G.cut (2^G.height)) ≤
      (if side then r else n+2*r)) :
    (navClock r G d T Lanes first:ℝ)≤headerFactor T*L r^2*n := by
  have S := Nav.Sweep.stripe_budget G d T Lanes first ordered anti lanes hr hn hi
    (by simpa using span false) (by simpa using span true)
  have B : (navClock r G d T Lanes first:ℝ)≤(1800+4*(T:ℝ))*n*L r^2 := by
    unfold L logUnit
    exact_mod_cast S
  exact B.trans_eq (by unfold headerFactor;ring)

theorem native_phase_charge (hn : r≤n) : (phaseClock r n:ℝ)≤40000*L r^2*n := by
  have z : (Seed.cols r n:ℝ)≤3*n := by exact_mod_cast (show Seed.cols r n≤3*n by unfold Seed.cols;omega)
  have x := L_pos r
  have y := L_ge r
  have C : L r≤L r^2 := by rw [pow_two];exact le_mul_of_one_le_right x.le y
  unfold phaseClock
  push_cast at z ⊢
  calc
    _ ≤ 1024*(3*(n:ℝ))*(13*L r) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left z (by norm_num)) (planes_rank r)
        (by positivity) (by positivity)
    _ = 39936*L r*n := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Extra measured initialization or finishing boilerplate outside
chamber, phase and headers is charged at a fixed coefficient. -/
theorem preflight_total (hr : 0<r) (hn : r≤n) (bits : b≤wordBits cw n)
    (hρ : 0≤ρ) (steps : ticks≤Preflight.bill r n b+seek+header+prep)
    (seekBound : seek≤phaseClock r n)
    (headerBound : (header:ℝ)≤headerFactor T*L r^2*n)
    (extra : prep≤startup*(logUnit r)^2*n) :
    (ticks:ℝ)≤totalPreFactor cw T startup*L r^3*light r n ρ := by
  have ℓ := L_pos r
  have ℓ1 := L_ge r
  have L2 : L r≤L r^2 := by rw [pow_two];exact le_mul_of_one_le_right ℓ.le ℓ1
  have L3 : L r^2≤L r^3 := by rw [pow_succ];exact le_mul_of_one_le_right (by positivity) ℓ1
  have F0 : 0≤preflightFactor cw 0 := by unfold preflightFactor;positivity
  have Z : 0≤totalPreFactor cw T startup := by unfold totalPreFactor headerFactor;positivity
  have P := preflight_rank_clock (extra:=0) (nav:=0) hr hn bits (by omega)
  rw [Nat.add_zero,chamberFee_agrees] at P
  have D := (show (seek:ℝ)≤phaseClock r n by exact_mod_cast seekBound).trans (native_phase_charge hn)
  have X : (prep:ℝ)≤startup*L r^2*n := by unfold L;exact_mod_cast extra
  have C : (ticks:ℝ)≤(Preflight.bill r n b:ℝ)+seek+header+prep := by exact_mod_cast steps
  have GP : (Preflight.bill r n b:ℝ)≤preflightFactor cw 0*L r^2*n := P.trans (by gcongr)
  have J : (ticks:ℝ)≤totalPreFactor cw T startup*L r^2*n := by
    unfold totalPreFactor;linarith only [C,GP,D,X,headerBound]
  refine J.trans (mul_le_mul (mul_le_mul_of_nonneg_left L3 Z) ?_ (Nat.cast_nonneg _) (by positivity))
  unfold light
  exact le_add_of_nonneg_right (by positivity)

theorem compact_preflight_total (hr : 0<r) (hn : r≤n) (hN : n≤N) (bits : b≤wordBits cw N)
    (steps : ticks≤Preflight.bill r n b+seek+header+prep) (seekBound : seek≤phaseClock r n)
    (headerBound : (header:ℝ)≤headerFactor T*L r^2*n) (extra : prep≤startup*(logUnit r)^2*n) :
    (ticks:ℝ)≤totalPreFactor cw T startup*L N^2*n := by
  have log := log_mono (hn.trans hN)
  have z := L_pos r
  have ℓ := L_pos N
  have ℓ1 := L_ge N
  have L2 : L N≤L N^2 := by rw [pow_two];exact le_mul_of_one_le_right ℓ.le ℓ1
  have P := preflight_ambient (extra:=0) (nav:=0) hr hn hN bits (by omega)
  rw [Nat.add_zero] at P
  have D := (show (seek:ℝ)≤phaseClock r n by exact_mod_cast seekBound).trans (native_phase_charge hn)
  have X : (prep:ℝ)≤startup*L r^2*n := by unfold L;exact_mod_cast extra
  have C : (ticks:ℝ)≤(Preflight.bill r n b:ℝ)+seek+header+prep := by exact_mod_cast steps
  have GP : (Preflight.bill r n b:ℝ)≤preflightFactor cw 0*L N^2*n := P.trans (by
    have Z : 0≤preflightFactor cw 0 := by unfold preflightFactor;positivity
    gcongr)
  have K : (seek:ℝ)+header+prep≤(headerFactor T+40000+startup)*L r^2*n := by
    linarith only [D,headerBound,X]
  have K' : (seek:ℝ)+header+prep≤(headerFactor T+40000+startup)*L N^2*n := K.trans (by
    have Z : 0≤headerFactor T+40000+startup := by unfold headerFactor;positivity
    gcongr)
  unfold totalPreFactor
  linarith only [C,GP,K']

theorem preflight_executed (G : Grid b) (d T Lanes : ℕ) (first : Bool→ℕ→ℕ)
    (hi : G.height=Cuts.height r) (hr : 0<r) (hn : r≤n) (lanes : 0<Lanes)
    (ordered : Monotone G.cut) (anti : ∀ side, Antitone (first side))
    (span : ∀ (side : Bool), first side (G.cut 0)-first side (G.cut (2^G.height)) ≤
      (if side then r else n+2*r))
    (bits : b≤wordBits cw n) (hρ : 0≤ρ)
    (steps : ticks≤Preflight.bill r n b+Band.Clinic.phaseCost r n (Cuts.total r)+
      navClock r G d T Lanes first+prep)
    (extra : prep≤startup*(logUnit r)^2*n) :
    (ticks:ℝ)≤totalPreFactor cw T startup*L r^3*light r n ρ :=
  preflight_total hr hn bits hρ steps (Band.Clinic.phase_bound hr)
    (native_header_charge G d T Lanes first hi hr hn lanes ordered anti span) extra

theorem compact_preflight_executed (G : Grid b) (d T Lanes : ℕ) (first : Bool→ℕ→ℕ)
    (hi : G.height=Cuts.height r) (hr : 0<r) (hn : r≤n) (hN : n≤N) (kcap : n≤r^2)
    (lanes : 0<Lanes) (ordered : Monotone G.cut) (anti : ∀ side, Antitone (first side))
    (span : ∀ (side : Bool), first side (G.cut 0)-first side (G.cut (2^G.height)) ≤
      (if side then r else n+2*r))
    (bits : b≤wordBits cw N)
    (steps : ticks≤Preflight.bill r n b+Band.Clinic.phaseCost r n (Cuts.total r)+
      navClock r G d T Lanes first+prep)
    (extra : prep≤startup*(logUnit r)^2*n) :
    (ticks:ℝ)≤totalPreFactor cw T startup*(r:ℝ)^4*L N^3 := by
  have P := compact_preflight_total hr hn hN bits steps (Band.Clinic.phase_bound hr)
    (native_header_charge G d T Lanes first hi hr hn lanes ordered anti span) extra
  have f : 0≤totalPreFactor cw T startup := by unfold totalPreFactor preflightFactor headerFactor;positivity
  have cap : (n:ℝ)≤(r:ℝ)^2 := by exact_mod_cast kcap
  have r₁ : (1:ℝ)≤r := by exact_mod_cast hr
  have e : (r:ℝ)^2≤(r:ℝ)^4 := by
    rw [show (r:ℝ)^4=(r:ℝ)^2*(r:ℝ)^2 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ r₁)
  have ℓ := L_pos N
  have L3 : L N^2≤L N^3 := by
    rw [pow_succ];exact le_mul_of_one_le_right (by positivity) (L_ge N)
  refine P.trans ?_
  rw [mul_right_comm (totalPreFactor cw T startup)]
  gcongr
  exact cap.trans e

/-- A compact prologue may touch each ambient word bit, even when its
own local rank is small. This arithmetic is safe at the original word
length without a false bound of the word width by a rank logarithm. -/
theorem compact_startup_bound {a c : ℕ}
    (hr : 0<r) (hn : r≤n) (hN : n≤N) (bits : b≤wordBits cw N)
    (clock : prep≤a*b+c*logUnit r+c) :
    prep≤(a*cw+2*c)*(logUnit N)^2*n := by
  have logs : logUnit r≤logUnit N := by
    have := log_mono (hn.trans hN)
    unfold L at this
    exact_mod_cast this
  have B : b≤cw*logUnit N := bits
  have K : 1≤logUnit N := by unfold logUnit;omega
  have P : logUnit N≤(logUnit N)^2*n := by
    rw [pow_two]
    exact (Nat.le_mul_of_pos_right _ K).trans (Nat.le_mul_of_pos_right _ (hr.trans_le hn))
  have A := Nat.mul_le_mul_left a B
  have R := Nat.mul_le_mul_left c logs
  have Z := Nat.mul_le_mul_left c K
  rw [Nat.mul_one] at Z
  have U : prep≤(a*cw+2*c)*logUnit N := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
    nlinarith only [clock,A,R,Z]
  refine U.trans ?_
  rw [Nat.mul_assoc (a*cw+2*c) ((logUnit N)^2) n]
  exact Nat.mul_le_mul_left _ P

theorem compact_preflight_ambient (G : Grid b) (d T Lanes : ℕ) (first : Bool→ℕ→ℕ)
    (hi : G.height=Cuts.height r) (hr : 0<r) (hn : r≤n) (hN : n≤N) (kcap : n≤r^2)
    (lanes : 0<Lanes) (ordered : Monotone G.cut) (anti : ∀ side, Antitone (first side))
    (span : ∀ (side : Bool), first side (G.cut 0)-first side (G.cut (2^G.height)) ≤
      (if side then r else n+2*r))
    (bits : b≤wordBits cw N)
    (steps : ticks≤Preflight.bill r n b+Band.Clinic.phaseCost r n (Cuts.total r)+
      navClock r G d T Lanes first+prep)
    (extra : prep≤startup*(logUnit N)^2*n) :
    (ticks:ℝ)≤totalPreFactor cw T startup*(r:ℝ)^4*L N^3 := by
  let core := Preflight.bill r n b+Band.Clinic.phaseCost r n (Cuts.total r)+navClock r G d T Lanes first
  have P := compact_preflight_executed G d T Lanes first hi hr hn hN kcap lanes ordered anti span
    bits (ticks:=core) (prep:=0) (startup:=0) (by simp [core]) (by omega)
  have D : (ticks:ℝ)≤(core:ℝ)+prep := by exact_mod_cast steps
  have E : (prep:ℝ)≤startup*L N^2*n := by unfold L;exact_mod_cast extra
  have ℓ := L_pos N
  have L3 : L N^2≤L N^3 := by rw [pow_succ];exact le_mul_of_one_le_right (by positivity) (L_ge N)
  have cap : (n:ℝ)≤(r:ℝ)^4 := by
    have H : (n:ℝ)≤(r:ℝ)^2 := by exact_mod_cast kcap
    have K : (1:ℝ)≤r := by exact_mod_cast hr
    refine H.trans ?_
    rw [show (r:ℝ)^4=(r:ℝ)^2*(r:ℝ)^2 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ K)
  have B := E.trans (show (startup:ℝ)*L N^2*n≤startup*L N^3*(r:ℝ)^4 by gcongr)
  unfold totalPreFactor at P ⊢
  push_cast at P ⊢
  linarith only [P,D,B]

end
end WMI.Search.Build.TrialRate
