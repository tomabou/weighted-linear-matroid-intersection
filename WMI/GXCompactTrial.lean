import WMI.GXPreflightBranches
import WMI.GXPreflightTier
import WMI.SearchPreflightComplete
import WMI.SearchClinicKitFamily
import WMI.SearchClinicCapacity

/-! Exact cap search on the retained instance, instantiated from the
live compact page, its mirrored bank, and original width. No independent
list of keys, search plan or precomputed trace is required. -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual WMI.Search.Build.Band WMI.Search.Build.TrialRate
open WMI.Search.Build.Rebase WMI.Search.Build.Rebase.DynamicLayout
open WMI.Cost.WideOuter.Reduced WMI.Cost.Wide
variable {F : Type} [Field F] [DecidableEq F]
variable {b r N i d q g h j y yBound minBox gBox power exp cw : ℕ}
  {raw : Problem F r N} {keep : Finset (Fin N)} {lab : Fin keep.card ≃ Kept keep}
  {m : Current raw keep d (i+1)} {z : WMI.Cost.Wide.Semantic.Phase m}
  {s : State b} {e : F ≃ Fin q} {η time : ℝ} {P : Engines e η g h}
  {B : Twin.Book F r keep.card} {perm : Shift r keep.card} {f : V (Kept keep ⊕ Fin r) r → Bool}
  {hb : 2^0≤b} {extra : ℕ → Cmd → ℕ} {mul : Cmd}

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem compact_trial
    (U : Generic.Page P 0 hb (seedEquiv lab) (columnEquiv lab) perm
      (lengthBits r N d-(i+1)) (P.tier y) j f z B s)
    (W : Generic.Echo.Guard P 0 hb (seedEquiv lab) z perm B s)
    (ha : raw.admissible d) (budget : Budget m) (R : Range r N d b) (cut : z.q.cut=0)
    (hy : 3≤y) (up : P.tier y≤yBound)
    (width : wordBits cw (Window b r keep.card)≤b)
    (kit : Clinic.UniformKit e η yBound minBox extra mul gBox power exp cw time) :
    ∀ t, Generic.QueueStart P (VBank.Z P r keep.card 0 perm) s t →
      Nonempty (CanonicalTrial P z t hb keep.card (s.reg 141).val (P.tier y) gBox 640 gBox
        (fun side => (B.cache side).history.length) (assembled P gBox) mul mul time) := by
  intro t ar
  have sp := U.live.axes.room.old
  have ht : 1≤P.tier y := by unfold Engines.tier;omega
  have degree : DynamicLayout.degree gBox (P.tier y)≤exp := by
    rw [kit.bound]
    unfold DynamicLayout.degree
    exact Nat.add_le_add_right (max_le_max le_rfl (Nat.add_le_add_right up _)) _
  have wide : wordBits (DynamicLayout.degree gBox (P.tier y)+2) (Window b r keep.card)≤b :=
    (Nat.mul_le_mul_right _ ((Nat.add_le_add_right degree 2).trans kit.width_queue)).trans width
  obtain ⟨span,low,fit⟩ := tier_bounds P sp hy wide
  obtain ⟨ρ,S⟩ := ofPage U W
  have src := U.source ar cut low fit
  have M := compact U ha budget R
  have hw : wordBits 7 (Window b r keep.card)≤b :=
    (Nat.mul_le_mul_right _ (show 7≤cw from le_trans (by decide) kit.width_radix)).trans width
  have lanes := Clinic.price_planes (show r≤Window b r keep.card by
    unfold Window Keys Seed.cols;omega) hw
  exact concrete_trial S M ar src (by omega) sp.rank ht span low wide lanes degree
    (kit.kit sp.pos sp.rank width)

end WMI.PivotCache.Rebase.Register.Preflight
