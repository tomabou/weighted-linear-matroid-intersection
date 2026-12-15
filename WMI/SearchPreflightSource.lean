import WMI.PivotRegisterArchive
import WMI.SearchDynamicPrologue
import WMI.CostPriorityWidth

/-! Input registers read by a cap-local search survive the archive
adapter. The logical seed data are not copied by the host. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX.Net.Priority WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual
variable {K : Type} [Field K] {q r n b γ γ' d i H y j kd p lo : ℕ}
variable {enc : K ≃ Fin q} {η : ℝ} {P : Engines enc η γ γ'}
variable {A : WMI.Contract.Problem K r n} {m : Match A d (i+1)}
variable {u : WMI.GX.Solver.Phase m} {Z : TwinDual.Layout r n} {s t : State b}

theorem ArchiveStart.seed_args (R : ArchiveStart P Z s t)
    (W : Source P u s lo p (ptr j n)) :
    SeedRAM.Args t (u.seedJob (SlotsInit.index false r n) (keybase r n) p lo) := by
  constructor
  all_goals rw [R.reg _ (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact W.args.labels | exact W.args.rows | exact W.args.limit |
    exact W.args.low | exact W.args.dest | exact W.args.deficit | exact W.args.top |
    exact W.args.keys | exact W.args.cut

theorem ArchiveStart.seed_resident (R : ArchiveStart P Z s t)
    (W : Source P u s lo p (ptr j n)) :
    Stage.Resident t u (SlotsInit.index false r n) (keybase r n) lo := by
  constructor
  · intro i hi; rw [R.mem];exact W.resident.basis i hi
  · intro i k hi hk; rw [R.mem];exact W.resident.left i k hi hk

theorem ArchiveStart.head (R : ArchiveStart P Z s t)
    (W : Source P u s lo p (ptr j n)) : t.reg 165=word b (p+3*r) :=
  (R.reg _ (by decide) (by decide) (by decide) (by decide)).trans W.pins.head

theorem ArchiveStart.queue (R : ArchiveStart P Z s t)
    (W : Source P u s lo p (ptr j n)) : t.reg 163=word b (ptr j n) :=
  (R.reg _ (by decide) (by decide) (by decide) (by decide)).trans W.pins.queue

end WMI.PivotCache.Rebase.Register

namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.GX.Net.Priority WMI.Search.Cut WMI.PivotCache.Seed

theorem mass_event (r n : ℕ) : Stage.eventMax r (n+r)≤mass r (Keys r n) := by
  have m := Nat.le_mul_of_pos_right (32*Keys r n+1) (Nat.two_pow_pos (Cuts.height r))
  have e : Stage.eventMax r (n+r)≤32*Keys r n+1 := by
    unfold Stage.eventMax Keys cols
    omega
  exact e.trans m

end WMI.Search.Build.Rebase.DynamicLayout
