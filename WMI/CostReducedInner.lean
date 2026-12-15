import WMI.CostReducedCycle

/-! Exact compact scale proof from the same native local passage.
All rates apply to the physically measured code on the paid GX run;
the sole externally supplied family consists of frozen preparation and
its hit/miss callbacks, never a supplied output basis. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.Cost (L)
noncomputable section

variable {F : Type} [Field F] {q b r n d g h cut y j : ℕ} {a : Problem F r n}
variable {e : F ≃ Fin q} {η ρ rate : ℝ} {B : Twin.Engines e η g h}
variable {arrange lap : Cmd}
local instance decEqInner : DecidableEq F := Classical.decEq F

structure StageSupply (B : Twin.Engines e η g h) (a : Problem F r n) (d b : ℕ) (hb : 1<b)
    (cut y j : ℕ) (arrange lap : Cmd) (ρ rate : ℝ) : Prop where
  text : (ScaleLoop.program lap (flushCompact B)).span<2^b
  supply : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {i : ℕ}
    {m : Current a keep d (i+1)} {o : State b},
    keep.card≤r^2 → Budget m →
    Armed (a:=a) (d:=d) B o (Nat.le_of_lt hb) (Wide.next m) (ProfileMirror.addr B keep.card) lab cut →
    ∃ (good : OrderGuard m b) (A₀ Γ K U V R σ : ℝ),
      Hooks B m lab o hb cut y j arrange lap good A₀ Γ K U V R ∧
      ScaleLoop.Rates r (keep.card+r) Γ K U V R ((r:ℝ)^ρ) σ ∧
      0≤K ∧ 0≤V ∧ B.Fits keep.card b ∧ B.cell keep.card+5+(keep.card+r+r)<2^b ∧
      boundaryFee B r keep.card 0 8+(B.reserve+11:ℕ)≤R ∧
      (bootCompactTicks B r keep.card y j:ℝ)+A₀≤3*(σ*(r*light r (keep.card+r) ((r:ℝ)^ρ))) ∧
      102*L r*σ≤rate

variable {hb : 1<b}

theorem inner_compiled (S : StageSupply B a d b hb cut y j arrange lap ρ rate) :
    Inner B a d b cut (compactCycle B y j arrange lap) hb ρ rate := by
  refine ⟨?_⟩
  intro keep lab i m o hk HB X digit
  obtain ⟨G,A₀,Γ,K,U,V,R,σ,H,Q,k,v,fits,width,closeFee,startFee,bill⟩ :=
    S.supply hk HB X
  obtain ⟨t,c,R',out,full,tape,run,paid,semantic,final⟩ :=
    compact_cycle X H Q HB k v fits width S.text closeFee startFee
  have nonneg : 0≤WMI.Cost.ledger R'.buffers ((r:ℝ)^ρ) := by
    unfold WMI.Cost.ledger
    have mass : 0≤R'.steps.scale.mass := by
      unfold WMI.Cost.Scale.mass WMI.Cost.Epochs.mass
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    unfold WMI.Cost.workEvents
    positivity
  exact ⟨t,c,R',out,full,tape,run,paid.trans (mul_le_mul_of_nonneg_right bill nonneg),semantic,final⟩

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

