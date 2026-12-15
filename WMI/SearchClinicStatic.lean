import WMI.PivotReverseMirrorStep
import WMI.SearchClinicFoot
import WMI.SearchClinicView

/-! # Recovering the semantic stripe image from both physical halves
All price words and source broadcasts occur in the same post-state as
the emitted numerical descriptor. Slot links use the suspended label
inverse on the left and the actual permutation map on the right. -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors active bankSrc width : ℕ}

variable {γ γ' io : ℕ} {η time : ℝ} {P : Twin.Engines enc η γ γ'}
variable {Bk : Twin.Book K r n} {perm : Bool → Equiv.Perm (Fin (cols r n))}
variable {hb : 2^H≤b}

open WMI.Search.Build.Rebase.DynamicLayout WMI.PivotCache.TwinDual
variable {E : Type} {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c E E}
variable [DecidableEq E] [DecidableEq K]
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)}
variable {ρ : Equiv.Perm (Fin r)} {X : BandTwin.Shape A n}
variable {G : Grid b} {lo hi : ℕ} {δ : ℝ} {keys : ℕ → ℕ}
noncomputable section



set_option maxHeartbeats 1000000
variable {count maskBase fwd frontier : ℕ}

theorem crop (x₀ : X.pos false=(Band.left A π (VBank.Z P r n H perm)).pos)
    (x₁ : X.pos true=(Band.right A ρ).pos) (side : Bool) :
    Stripe.Plan A side (Band.slots (X.inc side) lo hi hb)
      (BandTwin.first X side lo-BandTwin.first X side hi)
      (offsetItems A π (VBank.Z P r n H perm) ρ side (BandTwin.first X side hi)) := by
  have lab : Band.Labels A side (BandTwin.width r n side) (X.pos side)
      (fun i => offsetItems A π (VBank.Z P r n H perm) ρ side 0 i) := by
    cases side
    · rw [x₀];simp only [offsetItems,Nat.zero_add,Bool.false_eq_true,ite_false]
      exact (Band.left A π (VBank.Z P r n H perm)).labels
    · rw [x₁];simp only [offsetItems,Nat.zero_add,ite_true];exact (Band.right A ρ).labels
  have use := lab.crop (l:=lo) (k:=hi) (hb:=hb) (X.inc side)
  simp only [offsetItems,Nat.zero_add] at use
  exact use

theorem Foot.prices (built : Foot P Bk perm π ρ X hb g a line addr lo hi time δ side s)
    (R : ReverseMirror.Place.Live P Bk s H hb perm ρ)
    (aligned : Twin.Aligned π σ σ Bk A)
    (view : View A π (VBank.Z P r n H perm) ρ Bk s a maskBase fwd count keys)
    (x₀ : X.pos false=(Band.left A π (VBank.Z P r n H perm)).pos)
    (x₁ : X.pos true=(Band.right A ρ).pos)
    (p₀ : s.reg 178=word b (SlotsInit.inv false r n))
    (p₁ : s.reg 179=word b ((VBank.Z P r n H perm).data true).map)
    (low : TwinDual.stop (VBank.Z P r n H perm) q H≤frontier)
    (high : addr+beginAt side+13≤frontier) :
    Stripe.Static A (hmeta addr (cols r n) b r (cols r n+b) g line (srcBase a r n side) side)
      (field enc X side hb g line addr lo hi (Bk.cache side).history.length time δ)
      s side false addr (Numeric.pointer (VBank.Z P r n H perm) side) frontier
      (Numeric.rows Bk (VBank.Z P r n H perm) side) := by
  have plan := crop (lo:=lo) (hi:=hi) (hb:=hb) x₀ x₁ side
  have pool : Stripe.Pool A side s (srcBase a r n side)
      (Numeric.rows Bk (VBank.Z P r n H perm) side) := by
    cases side
    · exact view.left
    · exact view.right
  unfold Foot at built
  dsimp only at built
  refine ⟨?_,built.record,high,?_,plan.columns built.data,?_⟩
  · cases side
    · exact p₀
    · exact p₁
  · intro v hv
    exact Numeric.slots R.primal.axes aligned hv low
  · intro vs calls
    exact plan.operands built.data ⟨calls,fun v hv => pool.index v (calls _ hv)⟩

end
end WMI.Search.Build.Band.Clinic
