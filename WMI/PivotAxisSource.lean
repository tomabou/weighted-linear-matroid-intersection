import WMI.PivotRegisterBody
import WMI.GXCompactSource
import WMI.SearchDynamicQueue
import WMI.SearchDynamicPrologue
import WMI.SearchPriceWidthThreshold
import WMI.SearchPreflightSource

/-! A single ordinary-branch capacity proof at the width of the
*whole* compiled image, even though that image also contains the
retained subproblem algorithm. All queue words are at their real
addresses and the last cap may be r itself. -/
namespace WMI.PivotCache.Rebase.Register.Axis
open WMI.RAM WMI.Search WMI.Search.Build WMI.Search.Build.Rebase.DynamicLayout
open WMI.GX.Net WMI.GX.Net.Priority WMI.Contract WMI.Cost
open WMI.PivotCache.Bank WMI.PivotCache.Seed
variable {r n b cw y w : ℕ}

theorem local_width {c : ℕ} (le : r≤n)
    (floor : minimumFactor cw 2≤c) :
    wordBits cw (cols r n+wordBits c n)≤wordBits c n := by
  have z : cols r n≤(n+2)^2 := by unfold cols;nlinarith
  exact (self_width_atLeast cw 2 c floor n _ z).1


open WMI.GX WMI.PivotCache.TwinDual WMI.Cost.Trace
open WMI.PivotCache.Twin (Engines)
variable {F : Type} [Field F] {i d q g j k H : ℕ}
  {s t : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u : Solver.Phase m} {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g k}
  {B : Twin.Book F r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

theorem lifted_source (W : Ready P Z H hb y j u B s) (ar : Generic.QueueStart P Z s t)
    (bits : 1<b) (hy : 1≤y) (wk : wordBits (degree w y+2) (Window b r n)≤b) :
    Generic.Source u t n (s.reg 141).val (ptr y n) := by
  have hr := W.packed.room.old.pos
  have hn := W.packed.room.old.rank
  have nN : n≤Window b r n := by unfold Window Keys Seed.cols;omega
  have Q := (queue_bounds hr hn nN (Nat.le_add_right _ _) (Nat.le_add_left _ _) bits hy wk).2
  have room : Generic.highQueue b+Stage.eventMax r u.q.labels.length<2^b := by
    rw [W.phase.labels,Solver.length]
    exact lt_of_le_of_lt (Nat.add_le_add_left (mass_event r n) _) Q
  have L := W.live
  obtain ⟨v,R,rfl⟩ := ar
  refine ⟨(Generic.lift_saved _ 165 (by decide) (by decide)).trans (R.head L),
    Generic.lift_value _ bits,L.cursor,L.bound,room,bits,hr,L.width,L.fit,L.tags,L.clock,?_,?_⟩
  · have K := R.seed_args L
    constructor
    all_goals rw [Generic.lift_saved _ _ (by decide) (by decide)]
    all_goals first | exact K.labels | exact K.rows | exact K.limit | exact K.low | exact K.dest | exact K.deficit | exact K.top | exact K.keys | exact K.cut
  · have M := R.seed_resident L
    exact ⟨M.basis,M.left⟩

end WMI.PivotCache.Rebase.Register.Axis
