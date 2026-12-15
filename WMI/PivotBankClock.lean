import WMI.PivotMaybeFlush

/-! # Actual pivot / eager-probe instructions fit the aspect ledger -/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed WMI.Cost

def localFactor (q g : ℕ) := PackedMove.factor q+3*g+88

def ordinaryBill (q g r k columns L enter : ℕ) :=
  pivotTicks q g r k columns L enter+probeBill g r+2

theorem ordinary_nat {q g r k columns L enter : ℕ}
    (hr : 0<r) (hl : 0<L) (he : enter<columns) (hk : k<blockSize r) :
    ordinaryBill q g r k columns L enter ≤
      localFactor q g*(r+Rows.parts columns L)*blockSize r := by
  let M := r+Rows.parts columns L
  let B := blockSize r
  let A := PackedMove.factor q
  have hm : 0<M := by unfold M; omega
  have hb : 0<B := by unfold B blockSize; omega
  have hc₀ := PackedCommit.charged q k r columns L enter hl he hr
  have hc : PackedMove.ticks q r k columns L enter+1 ≤ A*M*(k+1) := by
    unfold PackedMove.ticks PackedPrep.ticks URefine.ticks
    change _ ≤ A*M*(k+1) at hc₀
    omega
  have hc' := hc.trans (Nat.mul_le_mul_left (A*M) (show k+1≤B from hk))
  have hprobe := probe_small g r
  change probeBill g r+2 ≤ (g+24)*B at hprobe
  have hover : 2*(g+32)≤2*(g+32)*B :=
    Nat.le_mul_of_pos_right _ hb
  have hover' : 2*(g+32)+probeBill g r+2≤(3*g+88)*B := by
    rw [show (3*g+88)*B = 2*(g+32)*B+(g+24)*B by ring]
    omega
  have hmul := Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right (3*g+88) hm)
  have hf : A*M*B+(3*g+88)*M*B=localFactor q g*M*B := by
    change A*M*B+(3*g+88)*M*B=(A+3*g+88)*M*B
    ring
  change _ ≤ localFactor q g*M*B
  rw [← hf]
  unfold ordinaryBill pivotTicks
  exact (show _ ≤ A*M*B+(3*g+88)*B by omega).trans (Nat.add_le_add_left hmul _)

theorem lane_log_nat (N : ℕ) (hN : 0<N) : logUnit N≤4*N := by
  have h := Nat.log2_le_self (N+2)
  unfold logUnit
  omega

noncomputable section

/-- The scalar U sweep is not assumed free when matrices are packed.
In the middle aspect the original input size is at least cubic in rank,
so r·logUnit(N) is itself at most a fixed multiple of N. -/
theorem cube_lanes {N r : ℕ} (hN : 0<N) (hc : r^3≤N) :
    (r:ℝ)*(logUnit N:ℝ) ≤ 11*N := by
  let root := (N:ℝ)^((1:ℝ)/3)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hNpos : 0<(N:ℝ) := by exact_mod_cast hN
  have hroot : 0<root := by unfold root; positivity
  have hr : (r:ℝ)≤root := by
    have h₀ : (r:ℝ)^3 ≤ N := by exact_mod_cast hc
    have h' := Real.rpow_le_rpow (by positivity : 0≤(r:ℝ)^3) h₀
      (by norm_num : (0:ℝ)≤1/3)
    rw [← Real.rpow_natCast_mul (by positivity)] at h'
    norm_num at h'
    exact h'
  have hlog : (logUnit N:ℝ)≤11*root := by
    have hR : 1≤root := Real.one_le_rpow hN1 (by norm_num)
    have hL := Cost.L_log hN
    change (logUnit N:ℝ)≤5+2*Real.log (N:ℝ) at hL
    have hrootlog := Real.log_le_self hroot.le
    change Real.log ((N:ℝ)^((1:ℝ)/3))≤root at hrootlog
    rw [Real.log_rpow hNpos] at hrootlog
    linarith
  have hpow : root*root≤(N:ℝ) := by
    unfold root
    rw [← Real.rpow_add hNpos]
    nth_rw 2 [← Real.rpow_one (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  exact (mul_le_mul hr hlog (by positivity) hroot.le).trans (by nlinarith)

theorem ordinary_clock {q g r k columns L enter N : ℕ}
    (hr : 0<r) (hl : 0<L) (he : enter<columns) (hk : k<blockSize r)
    (hPackets : ((r+Rows.parts columns L:ℕ):ℝ)*L ≤ 18*N) :
    ((ordinaryBill q g r k columns L enter:ℕ):ℝ) ≤
      36*(localFactor q g:ℝ)*N*Real.sqrt r/L := by
  have hNat := ordinary_nat (q:=q) (g:=g) hr hl he hk
  have hC : ((ordinaryBill q g r k columns L enter:ℕ):ℝ) ≤
    (localFactor q g:ℝ)*(r+Rows.parts columns L)*blockSize r := by exact_mod_cast hNat
  have hL : (0:ℝ)<L := by exact_mod_cast hl
  apply (le_div_iff₀ hL).mpr
  refine (mul_le_mul_of_nonneg_right hC hL.le).trans ?_
  push_cast at hPackets
  have est := mul_le_mul hPackets (blockSize_bounds hr).2
    (Nat.cast_nonneg (blockSize r)) (by positivity : (0:ℝ)≤18*N)
  have est' := mul_le_mul_of_nonneg_left est (Nat.cast_nonneg (localFactor q g))
  convert est' using 1 <;> ring

theorem middle_packets {N r columns : ℕ} (hN : 0<N) (hrN : r≤N)
    (hc : r^3≤N) (hCols : columns≤N+2*r) :
    ((r+Rows.parts columns (logUnit N):ℕ):ℝ)*logUnit N≤18*N := by
  have hLL := cube_lanes hN hc
  have hp := PackedMove.packetHorizon columns (logUnit N)
  have hp' : (Rows.parts columns (logUnit N):ℝ)*logUnit N≤(columns:ℝ)+logUnit N := by
    exact_mod_cast hp
  have hl' : (logUnit N:ℝ)≤4*N := by exact_mod_cast lane_log_nat N hN
  have hrc : (r:ℝ)≤N := by exact_mod_cast hrN
  have hn : (columns:ℝ)≤N+2*r := by exact_mod_cast hCols
  push_cast
  nlinarith

theorem middle_ordinary {q g r k columns enter N : ℕ}
    (hr : 0<r) (hN : 0<N) (he : enter<columns) (hk : k<blockSize r)
    (hrN : r≤N) (hc : r^3≤N) (hCols : columns≤N+2*r) :
    ((ordinaryBill q g r k columns (logUnit N) enter:ℕ):ℝ) ≤
      36*(localFactor q g:ℝ)*N*Real.sqrt r/(logUnit N) :=
  ordinary_clock hr (Nat.succ_pos _) he hk (middle_packets hN hrN hc hCols)

theorem scalar_ordinary {q g r k columns enter N : ℕ}
    (hr : 0<r) (he : enter<columns) (hk : k<blockSize r) (hrN : r≤N)
    (hCols : columns≤N+2*r) :
    ((ordinaryBill q g r k columns 1 enter:ℕ):ℝ) ≤
      36*(localFactor q g:ℝ)*N*Real.sqrt r := by
  have hg : ((r+Rows.parts columns 1:ℕ):ℝ)* (1:ℕ) ≤ 18*N := by
    have hl := Rows.parts_le (n:=columns) (L:=1) (by decide)
    have h : r+Rows.parts columns 1≤18*N := by omega
    exact_mod_cast (show (r+Rows.parts columns 1)*1≤18*N by simpa using h)
  simpa using ordinary_clock (q:=q) (g:=g) hr (by decide : 0<1) he hk hg

end
end WMI.PivotCache.Bank

