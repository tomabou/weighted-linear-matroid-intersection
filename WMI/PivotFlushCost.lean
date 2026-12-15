import WMI.PivotFlushComplete
import WMI.PivotPanelInterface
import WMI.PivotGatherCost
import WMI.CostLedger

/-!
# Total instruction tariff for a rank-wide packed flush

The multiplication extent is r+1, not r: the cache admits floor(sqrt r)+1
factors, including the extra factor when r is a perfect square. A final
incomplete panel costs at most one full panel. Its cost in a lane budget
is absorbed without assuming the rank is a polynomial fraction of n.
-/
namespace WMI.PivotCache.FlushCost
open WMI.Packed WMI.Cost
noncomputable section

variable {r k q n lanes : ℕ} {time η : ℝ}

def fixed (q : ℕ) := 101+39*q+12*q*q

private theorem overhead (q : ℕ) (hr : 0 < r) (hk : k ≤ blockSize r) :
    8+12+GatherReady.ticks q r k r+2+PlaneRect.rectCost q r r ≤ fixed q*r*r := by
  have hk' : k ≤ 2*r := by unfold blockSize at hk; have := Nat.sqrt_le_self r; omega
  have h₁ : r ≤ r*r := by simpa using Nat.mul_le_mul_left r hr
  have h₂ := Nat.mul_le_mul_left (14*q*r) hk'
  rw [show 14*q*r*(2*r) = 28*q*r*r by ring] at h₂
  have eq : 8+12+GatherReady.ticks q r k r+2+PlaneRect.rectCost q r r =
      51+18*r+9*k+14*q*r*k+(14+11*q+12*q*q)*r*r := by
    unfold GatherReady.ticks PlaneRect.rectCost PlaneRect.lineCost
    ring
  rw [eq,show fixed q*r*r = 87*(r*r)+28*q*r*r+(14+11*q+12*q*q)*r*r by
    unfold fixed; ring]
  omega

def coeff (time η : ℝ) (q : ℕ) := (fixed q:ℝ)+1+time*2^(2+η/2)

theorem panel (ht : 0 < time) (hη : 0 < η) (q : ℕ) (hr : 0 < r)
    (hk : k ≤ blockSize r) :
    ((8+PanelCallback.price time (2+η/2) q (r+1) r k r:ℕ):ℝ) ≤
      coeff time η q*(r:ℝ)^(2+η/2) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hx := Real.rpow_le_rpow_of_exponent_le hr' (by linarith : (2:ℝ) ≤ 2+η/2)
  rw [Real.rpow_two] at hx
  have hy := Real.one_le_rpow hr' (by linarith : (0:ℝ) ≤ 2+η/2)
  have hz := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((r+1:ℕ):ℝ))
    (by push_cast; linarith : ((r+1:ℕ):ℝ) ≤ 2*r) (by linarith : (0:ℝ) ≤ 2+η/2)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hz
  let E := time*((r+1:ℕ):ℝ)^(2+η/2)
  have h := Nat.ceil_lt_add_one (by unfold E; positivity : 0 ≤ E)
  have steps : 8+PanelCallback.price time (2+η/2) q (r+1) r k r ≤ fixed q*r*r+⌈E⌉₊ := by
    have := overhead q hr hk
    unfold PanelCallback.price PanelKernel.price E
    omega
  have hi : ((8+PanelCallback.price time (2+η/2) q (r+1) r k r:ℕ):ℝ) ≤
      (fixed q:ℝ)*r*r+⌈E⌉₊ := by exact_mod_cast steps
  apply hi.trans
  unfold coeff
  unfold E at *
  linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) (fixed q)),
    mul_le_mul_of_nonneg_left hz ht.le]

def clock (time η : ℝ) (q r k packets : ℕ) :=
  5+(8+PanelCallback.price time (2+η/2) q (r+1) r k r)*Rows.parts packets r

theorem packet_total (ht : 0 < time) (hη : 0 < η) (q packets : ℕ) (hr : 0 < r)
    (hk : k ≤ blockSize r) :
    (clock time η q r k packets:ℝ) ≤ (5+coeff time η q)*(packets+(r:ℝ))*(r:ℝ)^(1+η/2) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp := Real.one_le_rpow hr' (by linarith : (0:ℝ) ≤ 1+η/2)
  have h₀ : (1:ℝ) ≤ (packets+(r:ℝ))*(r:ℝ)^(1+η/2) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) packets]) hp
  have h : ((Rows.parts packets r):ℝ)*r ≤ packets+(r:ℝ) :=
    by exact_mod_cast GatherCost.panel_round r packets
  have rate := panel ht hη q hr hk
  rw [show (2:ℝ)+η/2 = 1+(1+η/2) by ring,Real.rpow_add (by positivity),Real.rpow_one] at rate
  rw [show (1:ℝ)+(1+η/2) = 2+η/2 by ring] at rate
  have h₁ := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) (Rows.parts packets r))
  have h₂ := mul_le_mul_of_nonneg_left h
    (by unfold coeff; positivity : (0:ℝ) ≤ coeff time η q*(r:ℝ)^(1+η/2))
  unfold clock
  rw [Nat.cast_add,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  linarith

/-- The extra partial panel scales with rank, not n. Use the aspect
ratio to compare its lane count against a small rank power. -/
private theorem ratio (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r lanes : ℕ, 0 < r → r ≤ n → lanes ≤ WMI.RAM.logUnit n →
      (r:ℝ)*lanes ≤ C*n*(r:ℝ)^(η/2) := by
  let δ := min 1 (η/2)
  obtain ⟨C,hC,H⟩ := log_power (ε:=δ) (by unfold δ; positivity) 1
  refine ⟨C,hC,?_⟩
  intro n r lanes hr hrn hl
  have hn : 0 < n := by omega
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hl' : (lanes:ℝ) ≤ C*(n:ℝ)^δ := by
    have Hn := H n hn
    rw [pow_one] at Hn
    exact le_trans (show (lanes:ℝ) ≤ L n by unfold L; exact_mod_cast hl) Hn
  have hdec := Real.rpow_le_rpow_of_nonpos hr₀ (by exact_mod_cast hrn : (r:ℝ) ≤ n)
    (by unfold δ; linarith [min_le_left (1:ℝ) (η/2)] : δ-1 ≤ 0)
  have aux (x : ℝ) (hx : 0 < x) : x^δ = x^(δ-1)*x := by
    rw [← Real.rpow_add_one hx.ne']
    ring_nf
  have hscale : (r:ℝ)*(n:ℝ)^δ ≤ n*(r:ℝ)^δ := by
    rw [aux _ hn₀,aux _ hr₀]
    linarith [mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (r:ℝ)*n)]
  have hmore := Real.rpow_le_rpow_of_exponent_le hr₁ (show δ≤η/2 from min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_left hl' hr₀.le,mul_le_mul_of_nonneg_left hscale hC.le,
    mul_le_mul_of_nonneg_left hmore (by positivity : (0:ℝ) ≤ C*n)]

theorem total (ht : 0 < time) (hη : 0 < η) (q : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n r lanes k : ℕ, 0 < r → r ≤ n → 0 < lanes →
      lanes ≤ WMI.RAM.logUnit n → k ≤ blockSize r →
      (clock time η q r k (Rows.parts n lanes):ℝ) ≤
        D*n*(r:ℝ)^(1+η)/lanes := by
  obtain ⟨C,hC,hratio⟩ := ratio hη
  let A := 5+coeff time η q
  have hA : 0 < A := by unfold A coeff; positivity
  refine ⟨A*(1+2*C),by positivity,?_⟩
  intro n r lanes k hr hrn hl hl' hk
  have h := packet_total ht hη q (Rows.parts n lanes) hr hk
  have hc := hratio n r lanes hr hrn hl'
  have hh : (Rows.parts n lanes+r)*(lanes:ℝ) ≤ n+2*((r:ℝ)*lanes) := by
    have hn : Rows.parts n lanes * lanes ≤ n + lanes := by
      unfold Rows.parts
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have hrl : lanes ≤ r*lanes := by simpa using Nat.mul_le_mul_right lanes hr
    exact_mod_cast (show (Rows.parts n lanes+r)*lanes ≤ n+2*(r*lanes) by
      rw [Nat.add_mul]; omega)
  have hpow := Real.one_le_rpow (by exact_mod_cast hr : (1:ℝ) ≤ r)
    (by positivity : 0 ≤ η/2)
  have hpack : (Rows.parts n lanes+r)*(lanes:ℝ) ≤ (1+2*C)*n*(r:ℝ)^(η/2) := by
    linarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α:=ℝ) n)]
  refine (le_div_iff₀ (by positivity : (0:ℝ) < lanes)).mpr ?_
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg lanes)).trans
  have hsplit : (r:ℝ)^(1+η) = (r:ℝ)^(η/2)*(r:ℝ)^(1+η/2) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  rw [hsplit]
  change A*_*(r:ℝ)^(1+η/2)*_ ≤ _
  linarith [mul_le_mul_of_nonneg_right hpack (by positivity : (0:ℝ) ≤ A*(r:ℝ)^(1+η/2))]

end
end WMI.PivotCache.FlushCost

namespace WMI.PivotCache.FlushCost
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.PivotCache.PlaneFlush
open WMI.PivotCache.PanelHeader

variable {F : Type} [Field F] {q : ℕ} {η : ℝ}

/-- One actual flush for any history up to the ledger capacity, with the
same code and shared width for all ranks, packet widths and partial panels.
The initial image contains the packed baseline and the two resident factors.
No packed product, literal bank, formula tape or computed pointer is assumed. -/
theorem charged (enc : F ≃ Fin q) (g : ℕ) (hη : 0 < η) :
    ∃ (cmd : Cmd) (cw space : ℕ) (D : ℝ), 0 < cw ∧ 0 < D ∧ PackedFlush.High cmd ∧
    ∀ N b r n lanes : ℕ, ∀ C : Cache F r n, wordBits cw N ≤ b →
      0 < r → r ≤ n → r ≤ N+1 → n ≤ (N+2)^g → C.history.length ≤ blockSize r →
      ∀ (hL : 0 < lanes) (hb : lanes ≤ b), lanes ≤ logUnit n →
      legalCode b (compile cmd) ∧
      ∀ (s : State b) (off : Word b) (pL sL pR sR addr ds scratch : ℕ),
        off.val ≤ (N+2)^g →
        PanelCallback.Room q r C.history.length (Rows.parts n lanes)
          pL sL pR sR addr ds scratch off.val →
        Persistent s off pL sL pR sR (r+1) C.history.length addr r scratch ds →
        s.reg 206 = word b (Rows.parts n lanes) → s.reg 207 = word b r →
        StateOf enc C s hL hb addr ds 0 →
        PanelCallback.Source enc C s lanes (Rows.parts n lanes) pL sL pR sR →
        ∃ t ticks, Exec cmd s ticks t ∧ RAM.run (compile cmd) (ticks+1) (word b 0) s = some t ∧
          ((ticks+1:ℕ):ℝ) ≤ D*n*(r:ℝ)^(1+η)/lanes ∧
          PanelKernel.Frame s t off.val ((N+2)^space) addr ds r scratch q ∧
          t.reg 85 = word b 0 ∧ StateOf enc C.flush t hL hb addr ds 0 := by
  obtain ⟨⟨cmd,c,space,time,hc,ht,hHigh,run⟩,_⟩ := PackedFlush.accelerated enc (g+4) hη
  obtain ⟨D,hD,hbound⟩ := total ht hη q
  let cw := c+RankOne.factor q g (compile cmd)
  refine ⟨cmd,cw,space,D,by unfold cw; omega,hD,hHigh,?_⟩
  intro N b r n lanes C hw hr hrn hrN hn hk hL hb hl
  obtain ⟨_,_,hbig⟩ := RankOne.enough q g N (compile cmd)
  have hw₁ : wordBits (RankOne.factor q g (compile cmd)) N ≤ b :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hw
  have hw₂ : wordBits c N ≤ b := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hw
  have fit := hbig.trans_le (Nat.pow_le_pow_right (by decide) hw₁)
  have nf := hn.trans_lt ((Nat.pow_le_pow_right (by omega) (show g ≤ g+3+1 by omega)).trans_lt fit)
  have np : Rows.parts n lanes ≤ n := by
    have ht := Nat.div_mul_le_self (n+lanes-1) lanes
    have hr' := Nat.mul_le_mul_right n hL
    by_contra! hh
    unfold Rows.parts at hh
    have he := Nat.mul_le_mul_right lanes hh
    rw [Nat.succ_mul] at he
    rw [Nat.one_mul,Nat.mul_comm lanes] at hr'
    omega
  have hbank : bank r C.history.length r ≤ (N+2)^(g+4) := by
    have hk' : C.history.length ≤ 2*r := by
      unfold blockSize at hk; have := Nat.sqrt_le_self r; omega
    have h1 : 4 ≤ (N+2)^2 := by nlinarith
    have h2 : r*r ≤ (N+2)^2 := by rw [pow_two]; gcongr <;> omega
    calc
      bank r C.history.length r ≤ r*(2*r)+(2*r)*r :=
        Nat.add_le_add (Nat.mul_le_mul_left r hk') (Nat.mul_le_mul_right r hk')
      _ = 4*(r*r) := by ring
      _ ≤ (N+2)^2*(N+2)^2 := Nat.mul_le_mul h1 h2
      _ ≤ (N+2)^(g+4) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨code,exec⟩ := run N b (r+1) r n (Rows.parts n lanes) r C hw₂ (by omega)
    (by omega) hr (np.trans_lt nf) (by omega) hbank
    (fun cols _ hc => ⟨by omega,by simpa [blockSize] using hk,by omega⟩)
  refine ⟨code,?_⟩
  intro s off pL sL pR sR addr ds scratch hoff room anchors hsize hwidth state factors
  have hoff' := hoff.trans (Nat.pow_le_pow_right (by omega) (show g ≤ g+4 by omega))
  obtain ⟨t,ticks,ex,hRun,charge,frame,z,image⟩ :=
    exec s off lanes pL sL pR sR addr ds scratch hoff' hL hb (PanelWalk.covers hL)
      room anchors hsize hwidth state factors
  have le : ticks+1 ≤ clock time η q r C.history.length (Rows.parts n lanes) := charge
  exact ⟨t,ticks,ex,hRun,(Nat.cast_le.mpr le).trans (hbound n r lanes _ hr hrn hL hl hk),
    frame,z,image⟩

end WMI.PivotCache.FlushCost
