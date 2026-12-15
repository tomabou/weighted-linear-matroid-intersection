import WMI.SearchDynamicLaunch
import WMI.GXCompactOffer

/-! A per-cap native trial bound pays the actual doubling retry tape.
The ordinary and retained GX routes use the same geometric sum. -/
namespace WMI.Search.Trials
open WMI.Cost Finset
noncomputable section

theorem spent_sum (J : Job) (i : ℕ) :
    (spent J i:ℝ)=∑ j ∈ range i, (per J (capAt J.r j):ℝ) := by
  induction i with
  | zero => simp [spent]
  | succ i ih => rw [spent,Nat.cast_add,ih,sum_range_succ]

theorem normal_right_le {r n h : ℕ} (hr : 0<r) (hh : h≤r) :
    normal r n h true≤n := by
  have p := Nat.mul_le_mul_left n hh
  have x : n*h+r-1<(n+1)*r := by rw [Nat.add_mul,Nat.one_mul];omega
  change (n*h+r-1)/r≤n
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr).mpr x)

theorem per_flat {J : Job} {K : ℝ} {h : ℕ} (pos : 0<h) (le : h≤J.r)
    (flat : ((J.clocks h + 5*J.n+22:ℕ):ℝ)≤K) :
    (per J h:ℝ)≤K*Real.sqrt h := by
  have q := normal_right_le (n:=J.n) (pos.trans_le le) le
  have one : (1:ℝ)≤h := by exact_mod_cast pos
  have s : 1≤Real.sqrt h := Real.one_le_sqrt.mpr one
  have upper : (per J h:ℝ)≤K := by
    refine le_trans ?_ flat
    exact_mod_cast (show per J h≤J.clocks h+5*J.n+22 by unfold per;omega)
  exact upper.trans (le_mul_of_one_le_right (le_trans (Nat.cast_nonneg _) upper) s)

theorem spend_geometric {J : Job} {K : ℝ} (K₀ : 0≤K)
    (perCap : ∀ h, 0<h → h≤J.r → (per J h:ℝ)≤K*Real.sqrt h)
    (hr : 0<J.r) {t : ℕ} (earlier : ∀ i<t, 2^i<J.r) :
    (spent J (t+1):ℝ) ≤ (5*K)*Real.sqrt (capAt J.r t) := by
  rw [spent_sum]
  calc
    _ ≤ ∑ i ∈ range (t+1), K*Real.sqrt (capAt J.r i) := by
      refine sum_le_sum (fun j _=>perCap _ ?_ ?_)
      · unfold capAt
        exact lt_min (Nat.two_pow_pos _) hr
      · exact min_le_right _ _
    _ = K*(∑ i ∈ range (t+1), Real.sqrt (capAt J.r i)) := by rw [Finset.mul_sum]
    _ ≤ K*(5*Real.sqrt (capAt J.r t)) := mul_le_mul_of_nonneg_left (trials_mass earlier) K₀
    _ = _ := by ring

end
end WMI.Search.Trials

namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Cost.Trace WMI.Contract WMI.Packed WMI.Search WMI.GX WMI.GX.Net.Priority
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual
noncomputable section

variable {F E : Type} [Field F] [DecidableEq E] [DecidableEq F]
  {q b r n d i g h y H : ℕ} {A : Problem F r n} {M : Match A d (i+1)}
  {e : F ≃ Fin q} {η K : ℝ} {P : Twin.Engines e η g h}
  {Z : TwinDual.Layout r n} {s : State b} {left right setup : Cmd}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u : Stage c E E}
  {z : Solver.Phase M} {C : Calls}

/-- The supplier lowers an actual archive start and establishes the
cost of *one* trial at any feasible cap. This is not a premise about
the output, which Launch.produce computes in the RAM. -/
def PerCap (P : Twin.Engines e η g h) (Z : TwinDual.Layout r n)
    (u : Stage c E E) (s : State b) (setup left right : Cmd) (y : ℕ) (K : ℝ) :=
  ∀ t, ArchiveStart P Z s t →
    ∃ J : Trials.Job, Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n)
      (keybase r n) (ptr y n) J setup left right ∧
    ∀ h, 0<h → h≤r → (Trials.per J h:ℝ)≤K*Real.sqrt h

theorem Generic.work_from_caps (hr : 0<r) (K₀ : 0≤K)
    (supply : PerCap P Z u s setup left right y K) :
    Generic.SearchWork P Z u s setup left right y (5*K) := by
  intro t arch
  obtain ⟨J,L,all⟩ := supply t arch
  refine ⟨J,L,?_⟩
  intro a _ cap prev
  rw [cap,←L.rank]
  exact Trials.spend_geometric K₀
    (fun h pos le=>all h pos (le.trans_eq L.rank)) (L.rank.symm ▸ hr)
    (fun j hj=>(prev j hj).trans_eq L.rank.symm)

theorem work_from_caps (hr : 0<r) (K₀ : 0≤K)
    (supply : PerCap P Z z s C.setup C.left C.right y K) :
    Work (Z:=Z) P z s C y (5*K) := by
  exact ⟨Generic.work_from_caps hr K₀ supply⟩

end
end WMI.PivotCache.Rebase.Register

