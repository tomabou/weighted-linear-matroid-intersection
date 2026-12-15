import WMI.GXPlateInput
import WMI.PivotRebaseEndpoint

/-!
# The unreduced phase is an instance of the shared input interface
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate
open WMI.RAM WMI.Contract WMI.Cost WMI.Cost.Trace WMI.GX.Net.Priority
open WMI.PivotCache WMI.Search

variable {F : Type} [Field F] {r n b q g h d i D a : ℕ}
variable {s : State b} {e : F ≃ Fin q} {hb : logUnit n ≤ b}
variable {A : Problem F r n} {m : Match A d (i+1)} {u : Solver.Phase m}
variable {B : Twin.Book F r n} {es : List Event} {f : V (Solver.Ground n r) r → Bool}

theorem fullInput (R : Ink.Ready u s a D es e B g h hb f) :
    Base u s a D es f (Atlas.sources r n) := by
  have hr := R.present.space.pos
  have price := R.price
  have bound := R.small
  unfold Seed.cols at price
  refine ⟨hr,R.align,R.after,?_,R.small,
    fun side l => edited_clean R.bounds R.active R.stamp hr es side l,?_,?_⟩
  · rw [R.stamp.labels,Solver.length];omega
  · intro side
    rw [R.stamp.labels,Solver.length]
    have := R.below
    unfold SlotsInit.stop Seed.cols at this
    unfold Atlas.sources SlotsInit.index Seed.cols
    split <;> omega
  · intro nd space
    exact Atlas.table_ready R.present R.maps R.stamp (by unfold Seed.cols;omega) nd space

theorem fullWeights (R : Ink.Ready u s a D es e B g h hb f) (W : Rebase.Values m s)
    (j : Solver.Ground n r) :
    s.mem (word b ((First.layout r n).wt+u.p.tag (.inl j))) = Signed.enc b ((round m).w j) := by
  have got : (u.p.tag (.inl j)) = Prepare.idx j := by rw [R.maps.tags];rfl
  rw [got,←W.wt,Edit.enc_dec]

end WMI.GX.Net.Physical.Book.Link.Build.Plate
