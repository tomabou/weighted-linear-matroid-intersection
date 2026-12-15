import WMI.SearchLeafMateGeneric
import WMI.GXCompactBudget
import WMI.GXCompactPage

/-! Reuse the identical physical signed mate command on the compact
profile, measured at compact length, with width still taken from the
original input. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cost.Trace WMI.Cost.Wide WMI.Cost.PriceWidth
open WMI.PivotCache WMI.PivotCache.Rebase WMI.PivotCache.TwinDual WMI.PivotCache.Seed
open WMI.GX WMI.GX.Net
open WMI.Search.LeafCursor
variable {F : Type} [Field F] {r n b d i H q g h p y j : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Twin.Engines e η g h}
  {a : Problem F r n} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
  {m : Current a keep d (i+1)} {z : WMI.Cost.Wide.Semantic.Phase m}
  {s : State b} {B : Twin.Book F r keep.card} {perm : Bool→Fin (cols r keep.card)≃Fin (cols r keep.card)} {hb : 2^H≤b}
  {f : V (Kept keep ⊕ Fin r) r → Bool}

theorem compact_mate_tags :
    MateTape.Generic.Tags (seedEquiv (r:=r) lab) (columnEquiv (r:=r) lab) := by
  constructor
  · intro v
    cases v <;> rfl
  · intro v
    change keep.card+r≤keep.card+r+v.val
    omega

theorem compact_mate [DecidableEq F] (U : Register.Generic.Page P H hb (seedEquiv lab) (columnEquiv lab) perm
      (lengthBits r n d-(i+1)) y j f z B s)
    (ha : a.admissible d) (budget : Budget m) (R : Range r n d b)
    (extra : 2*(First.top r n d+1)<2^b)
    (lo : SlotsInit.stop r keep.card≤p) (hi : p+2*cols r keep.card<2^b)
    (base : s.reg 234=word b p) :
    ∃ t k, Exec MateTape.native s k t ∧ k≤37+36*cols r keep.card ∧
      (∀ (side : Bool) v, t.mem (word b (p+2*z.p.tag v+side.toNat))=
        word b ((z.q.graph.mate side (z.p.tag v)).toNat)) ∧
      MateTape.Frame s t p (2*cols r keep.card) ∧
      (∀ j, MateTape.Protected j → t.reg j=s.reg j) := by
  have T := compact_mate_tags (r:=r) (lab:=lab)
  have wt (v : Kept keep ⊕ Fin r) : s.mem (word b ((First.layout r keep.card).wt+(columnEquiv lab v).val))=
      Signed.enc b ((Wide.next m).w v) := by
    have W := U.wages v
    rwa [U.aligned.tags,T.live] at W
  have w0 (v : Kept keep ⊕ Fin r) : Signed.Fits b ((Wide.next m).w v) := by
    have W := Budget.weights m ha v
    unfold Signed.Fits
    omega
  have w1 (v : Kept keep ⊕ Fin r) : Signed.Fits b ((Wide.next m).w v-1) := by
    have W := Budget.weights m ha v
    have A := Int.natAbs_sub_le ((Wide.next m).w v) 1
    unfold Signed.Fits
    omega
  have gap (v : Kept keep ⊕ Fin r) : Signed.Fits b (z.x (.inl v)-(-z.y (.inl v))) := by
    have P := R.price budget.length
    rw [←envelope_step] at P
    obtain ⟨x,y⟩ := U.stamp.small (.inl v)
    have delta := U.stamp.delta
    have sum := Int.natAbs_sub_le (z.x (.inl v)) (-z.y (.inl v))
    rw [Int.natAbs_neg] at sum
    unfold Signed.Fits
    omega
  exact MateTape.Generic.phase_exec U.live.axes T U.aligned U.stamp.aligned U.keys base
    (MateTape.room_of lo hi ha.1) wt w0 w1 gap

end WMI.Cost.WideOuter.Reduced
