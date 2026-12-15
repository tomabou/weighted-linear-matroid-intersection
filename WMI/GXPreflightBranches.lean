import WMI.GXPreflightArchive
import WMI.SearchLeafMateCompact
import WMI.PivotRegisterBase

/-! # Preflight resident data for both physical branch choices -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

variable {start stride : ℕ}

open WMI.Search.LeafCursor WMI.Search.Nested.Dispatch
open WMI.Search.Build (Grid Breaks ModeImage)
open WMI.Search.Build.ModeInput
variable [DecidableEq E] [DecidableEq F] {arc hh : ℕ} {G : Search.Build.Grid b} {xs : List Cuts.Key}

open WMI.Search.Build.Band WMI.GX.Net.Lane
variable {ρ : Equiv.Perm (Fin r)} {pts : List Native.Point} {cs : List ℕ}
set_option maxRecDepth 4096

open WMI.Search.Build.Rebase.DynamicLayout 
variable {w : ℕ}

omit [DecidableEq E] [DecidableEq F] in
theorem weight_margin (R : Range r N d b) (hr : 0<r) :
    2*(First.top r N d+1)<2^b := by
  have h := R.price (l:=lengthBits r N d) le_rfl
  have hl : First.top r N d<2^(lengthBits r N d) :=
    Nat.lt_log2_self
  have bound := Nat.mul_le_mul_right (2^(lengthBits r N d)-1)
    (show 1≤9*r by omega)
  rw [one_mul,Nat.mul_sub,Nat.mul_one] at bound
  unfold envelope at h
  omega

omit [DecidableEq E] [DecidableEq F] in
theorem signed (R : Range r N d b) (hr : 0<r) {x : ℤ} (w : x.natAbs≤First.top r N d) :
    Signed.Fits b x ∧ Signed.Fits b (x-1) := by
  have p := weight_margin R hr
  have q := Int.natAbs_sub_le x 1
  unfold Signed.Fits
  omega

section compact
open WMI.Cost.WideOuter.Reduced WMI.Cost.Wide
variable {raw : Problem F r N} {keep : Finset (Fin N)} {lab : Fin keep.card ≃ Kept keep}
  {m : Current raw keep d (i+1)} {z : WMI.Cost.Wide.Semantic.Phase m}
  {B : Twin.Book F r keep.card} {perm : Shift r keep.card} {f : V (Kept keep ⊕ Fin r) r → Bool}

omit [DecidableEq F] in
theorem compact (U : Generic.Page P H hb (seedEquiv lab) (columnEquiv lab) perm
      (lengthBits r N d-(i+1)) y j f z B s)
    (ha : raw.admissible d) (budget : Budget m) (R : Range r N d b) :
    Resident z B f (seedEquiv lab) (columnEquiv lab) s := by
  refine nativeOf (stored U R budget.length) U.live.axes compact_mate_tags U.aligned U.wages
    (fun v => (signed R ha.1 (Budget.weights m ha v)).1)
    (fun v => (signed R ha.1 (Budget.weights m ha v)).2) ?_
  intro v
  have cap := R.price budget.length
  rw [←envelope_step] at cap
  obtain ⟨x,y⟩ := U.stamp.small (.inl v)
  have delta := U.stamp.delta
  have sum := Int.natAbs_sub_le (z.x (.inl v)) (-z.y (.inl v))
  rw [Int.natAbs_neg] at sum
  unfold Signed.Fits
  omega

end compact

section full
variable {raw : Problem F r n} {m : Match raw d (i+1)} {u : Solver.Phase m}
    {f : V (Solver.Ground n r) r → Bool}

omit [DecidableEq F] in
theorem full (ha : raw.admissible d) (R : Range r n d b) (act : Active m)
    (U : Register.Ready P (VBank.Z P r n H perm) H hb y j u B s) (D : Values m s)
    (keys : Edit.Initial u s (keybase r n) f) :
    Resident u B f (Seed.index r n) finSumFinEquiv s := by
  have T : MateTape.Generic.Tags (Seed.index r n) finSumFinEquiv := by
    constructor
    · intro z;cases z <;> rfl
    · intro z;change n+r≤n+r+z.val;omega
  have F₀ := U.aligned
  have wt (v : Solver.Ground n r) : ((round m).w v).natAbs ≤ First.top r n d := by
    rw [round_goal]
    exact (Step.signedPrefix_magnitude _ _).trans (Prepare.padded_bound ha.2.2.1 ha.1 _)
  refine nativeOf ?_ U.packed T F₀ (wages F₀ D)
    (fun v => (signed R ha.1 (wt v)).1)
    (fun v => (signed R ha.1 (wt v)).2) (MateTape.gap_fits R U.phase act)
  have len : u.q.labels.length=n+r := U.phase.labels ▸ Solver.length
  refine ⟨ha.1,U.packed.rows,U.packed.cols,len,official ha F₀ U.phase,len.symm ▸ U.phase.clock,
    keys,?_,?_,fun x => (U.packed.one x).labels⟩
  · intro x l
    have h := edited_clean R act U.phase ha.1 [] x l
    cases l <;> cases x <;> simpa [value,edited,editedLeft,editedRight] using h
  · intro x j
    rw [F₀.tags]
    change ((B.layout x).basic j).val=_
    cases x
    · rw [F₀.left.basic,u.q.grid.left];rfl
    · rw [F₀.right.basic,u.q.grid.right];rfl

omit [DecidableEq F] in
theorem full_base
    (U : Register.Ready P (VBank.Z P r n H perm) H hb y j u B s)
    (I : ReverseMirror.Place.Live P B s H hb perm ρ)
    (O : u.ActiveOrder (fun e => ((perm false).symm (Seed.index r n (.inl e))).val)
      (fun j => (ρ.symm j).val)) :
    Base P H hb perm u B (Seed.index r n) finSumFinEquiv ρ s := by
  obtain ⟨_,port⟩ := U.port
  exact ⟨I,U.slack,U.aligned,O,port.image.left,port.image.right⟩

end full

end WMI.PivotCache.Rebase.Register.Preflight
