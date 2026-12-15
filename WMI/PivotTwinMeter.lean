import WMI.PivotTwinPlan
import WMI.PivotBankBill
import WMI.PivotCapacityCounter

/-! # Same-trajectory pivot and eager-flush cost for the two-bank command -/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.PivotCache.Seed WMI.PivotCache.Bank
variable {F : Type} [Field F] {b q r n g h : ℕ} {s : State b}
  {e : F ≃ Fin q} {hb : logUnit n≤b} {η : ℝ}
  {B : Book F r n} {x : Bool} {P : Engines e η g h}

theorem Price.split {live k : ℕ} (p : Price P x r n live k) :
    (live<blockSize r ∧ k=probeBill (side g h x) r+1) ∨
      (live=blockSize r ∧ ∃ f, k=probeBill (side g h x) r+(1+flushBill (side g h x) f+1) ∧
        ((f+1:ℕ):ℝ)≤P.D x*(cols r n)*(r:ℝ)^(1+η)/logUnit n) := by
  cases p with
  | light lt => exact Or.inl ⟨lt,rfl⟩
  | heavy h => exact Or.inr ⟨rfl,_,rfl,h⟩

theorem log_cols : logUnit n≤logUnit (cols r n) := by
  have h : n≤cols r n := by unfold cols;omega
  apply Nat.succ_le_succ
  by_contra! h'
  have bad := (Nat.lt_log2_self (n:=cols r n+2)).trans_le
    ((Nat.pow_le_pow_right (by decide) h').trans
      (Nat.log2_self_le (by omega : n+2 ≠ 0)))
  omega

noncomputable def pivotUnit (q g h r n : ℕ) (x : Bool) : ℝ :=
  36*(localFactor q (side g h x):ℝ)*n*Real.sqrt r/(logUnit n)

noncomputable def flushUnit (P : Engines e η g h) (x : Bool) (r n : ℕ) :=
  flushRate (side g h x) (P.D x) η r (cols r n) (logUnit n)

theorem Price.middle {k : ℕ} {j : Fin (n+r)}
    (p : Price P x r n ((B.cache x).history.length+1) k)
    (hr : 0<r) (hrn : r≤n) (hc : r^3≤n) (hs : B.slack) (hη : 0≤η) :
    ((B.ticks q g h x j+k+1:ℕ):ℝ) ≤
      pivotUnit q g h r n x +
        (if (B.cache x).history.length+1=blockSize r then flushUnit P x r n else 0) := by
  have hL : 0<logUnit n := Nat.succ_pos _
  have hCols : 0<cols r n := by unfold cols;omega
  have split := p.split
  have base := event_split (q:=q) (enter:=((B.layout x).free j).val) hr hL hCols hη log_cols split
  have ordinary := middle_ordinary (q:=q) (g:=side g h x) hr (hr.trans_le hrn)
    ((B.layout x).free j).isLt (hs x) hrn hc
    (by unfold cols;omega : cols r n≤n+2*r)
  unfold Book.ticks pivotUnit flushUnit
  exact base.trans (add_le_add ordinary le_rfl)

/-- Numerical correctness and the paid middle-branch envelope are for
one identical run of the two-bank command. -/
theorem Present.paid_middle {i : Fin r} {j : Fin (n+r)}
    (H : Present e B s hb g h) (width : P.Fits n b) (sl : B.slack)
    (A : Labels.Args s (SlotsInit.index x r n) (SlotsInit.inv x r n) i j)
    (hc : r^3≤n) (hη : 0≤η) :
    ∃ t k, Exec (P.change x) s (B.ticks q g h x j+k) t ∧
      Present e (B.advance x i j) t hb g h ∧ Saved P s t r n ∧ Controls s t ∧
      (B.advance x i j).slack ∧
      ((B.ticks q g h x j+k+1:ℕ):ℝ) ≤
        pivotUnit q g h r n x +
          (if (B.cache x).history.length+1=blockSize r then flushUnit P x r n else 0) := by
  obtain ⟨t,k,he,ht,hf,hw,price,sl'⟩ := H.paid width sl A
  exact ⟨t,k,he,ht,hf,hw,sl',price.middle H.space.pos H.space.rank hc sl hη⟩


/-- The dense estimate does not depend on packet speedup or a cubic aspect. -/
theorem dense_ordinary {q g r k columns L enter N : ℕ}
    (hr : 0<r) (hl : 0<L) (he : enter<columns) (hk : k<blockSize r)
    (hrN : r≤N) (hCols : columns≤N+2*r) :
    ((ordinaryBill q g r k columns L enter:ℕ):ℝ) ≤
      36*(localFactor q g:ℝ)*N*Real.sqrt r := by
  have hN : r+Rows.parts columns L≤4*N := by
    have hP := Rows.parts_le (n:=columns) hl
    omega
  have hR : ((r+Rows.parts columns L:ℕ):ℝ)≤4*N := by exact_mod_cast hN
  have hNat := ordinary_nat (q:=q) (g:=g) hr hl he hk
  have hC : ((ordinaryBill q g r k columns L enter:ℕ):ℝ)≤
    (localFactor q g:ℝ)*((r+Rows.parts columns L:ℕ):ℝ)*blockSize r := by exact_mod_cast hNat
  have hM := mul_le_mul hR (blockSize_bounds hr).2
    (Nat.cast_nonneg (blockSize r)) (by positivity : (0:ℝ)≤4*N)
  have hM' := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (localFactor q g))
  calc
    _ ≤ (localFactor q g:ℝ)*(4*N*(2*Real.sqrt r)) := by
      rw [← mul_assoc] at hM'
      exact hC.trans hM'
    _ = 8*(localFactor q g:ℝ)*N*Real.sqrt r := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Fixed, per-side instruction coefficient, evaluated on the real input
size. The middle branch charges padded columns separately. -/
noncomputable def Engines.unit (_P : Engines e η g h) (x : Bool) (r n : ℕ) : ℝ :=
  if r^3≤n then pivotUnit q g h r n x
  else 36*(localFactor q (side g h x):ℝ)*n*Real.sqrt r

noncomputable def Engines.surcharge (P : Engines e η g h) (x : Bool) (r n : ℕ) : ℝ :=
  flushUnit P x r n

theorem Price.bound_with_halt {k a : ℕ}
    (p : Price P x r n (k+1) a) (hr : 0<r) (hn : r≤n)
    (hk : k<blockSize r) (enter : Fin (cols r n)) (hη : 0≤η) :
    ((pivotTicks q (side g h x) r k (cols r n) (logUnit n) enter.val+a+1:ℕ):ℝ) ≤
      P.unit x r n+(Bank.fires (blockSize r) k:ℝ)*P.surcharge x r n := by
  have hL : 0<logUnit n := Nat.succ_pos _
  have hCols : 0<cols r n := by unfold cols;omega
  have hcols : cols r n≤n+2*r := by unfold cols;omega
  have hOrd : ((ordinaryBill q (side g h x) r k (cols r n) (logUnit n) enter.val:ℕ):ℝ)
      ≤ P.unit x r n := by
    unfold Engines.unit
    split
    · exact middle_ordinary hr (hr.trans_le hn) enter.isLt hk hn (by assumption) hcols
    · exact dense_ordinary hr hL enter.isLt hk hn hcols
  have base := event_split (q:=q) (enter:=enter.val) hr hL hCols hη log_cols p.split
  have eq : (if k+1=blockSize r then flushRate (side g h x) (P.D x) η r (cols r n) (logUnit n) else 0)
      = (Bank.fires (blockSize r) k:ℝ)*P.surcharge x r n := by
    unfold Bank.fires Engines.surcharge flushUnit
    split <;> simp_all
  rw [eq] at base
  exact base.trans (add_le_add hOrd le_rfl)

theorem Price.bound {k a : ℕ}
    (p : Price P x r n (k+1) a) (hr : 0<r) (hn : r≤n)
    (hk : k<blockSize r) (enter : Fin (cols r n)) (hη : 0≤η) :
    ((pivotTicks q (side g h x) r k (cols r n) (logUnit n) enter.val+a:ℕ):ℝ) ≤
      P.unit x r n+(Bank.fires (blockSize r) k:ℝ)*P.surcharge x r n := by
  exact (Nat.cast_le.mpr (Nat.le_succ _)).trans (p.bound_with_halt hr hn hk enter hη)

end WMI.PivotCache.Twin

