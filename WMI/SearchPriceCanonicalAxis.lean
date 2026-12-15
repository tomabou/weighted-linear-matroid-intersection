import WMI.SearchPriceCanonicalTrial

/-! Ordinary Axis adapter from the native canonical launcher to its
complete per-cap tariff. No independent ledger or panel price is left
as a caller-supplied premise. -/
namespace WMI.PivotCache.Rebase.Register.Axis
open WMI.RAM WMI.Search WMI.Search.Build.TrialRate WMI.Search.Cut
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Contract WMI.Cost
open WMI.Packed WMI.PivotCache WMI.PivotCache.Bank WMI.Cost.Trace
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] {b r n d q g j y H Q cw : ℕ}
    {A : Problem F r n} {e : F ≃ Fin q} {η time : ℝ} {P : Engines e η g j}
    {ha : A.admissible d} {hb : 2^H≤b} {preflight left right : Cmd}
    {jS w T gBox : ℕ}

def CanonicalStages (P : Engines e η g j) (_ha : A.admissible d) (hb : 2^H≤b)
    (y jS w T gBox : ℕ) (preflight left right : Cmd) (time : ℝ) :=
  ∀ {i} {m : Match A d (i+1)} {orig perm} {u : Solver.Phase m} {B s},
    Active m → Live (plain P m b H) orig (VBank.Z P r n H perm) hb y jS u B s →
    Aligned P u B s hb perm → 0<u.state.deficit →
    ∀ t, Generic.QueueStart P (VBank.Z P r n H perm) s t →
      Nonempty (CanonicalTrial P u t hb n (s.reg 141).val y w T gBox
        (fun side => (B.cache side).history.length) preflight left right time)

theorem CanonicalStages.mobile
    (W : CanonicalStages P ha hb y jS w T gBox preflight left right time)
    (depthEq : H=depth r n Q) (mode : Full.Mode n r Q) (bits : b≤wordBits cw n) :
    MobileStages P ha hb y jS Q preflight left right time
      (totalPreFactor cw T (ordinaryStartup P w cw Q)) := by
  intro i m orig perm u B s act live order nef t archive
  obtain ⟨C⟩ := W act live order nef t archive
  have labels : n≤u.q.labels.length := by rw [live.ready.phase.labels,Solver.length];omega
  refine ⟨_,C.base,C.queue,fun _=>canonicalPre P w r n b T,C.launch,?_⟩
  exact C.ordinary labels depthEq mode ha.1 ha.2.1 bits (fun i => (live.ready.slack i).le)

end
end WMI.PivotCache.Rebase.Register.Axis
