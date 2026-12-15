import WMI.SearchLeafMatePhase

/-! Flat RAM lease and original-width arithmetic for the genuine signed
leaf mate pass. The destination is a caller-selected trial interval;
it need not be a special register-mapped type or zero-initialized. -/
namespace WMI.Search.LeafCursor.MateTape
open WMI.RAM WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth
open WMI.GX
open WMI.PivotCache WMI.PivotCache.Seed WMI.PivotCache.Rebase
variable {F : Type} [Field F] {b q r n d i p aBits : ℕ} {a : Problem F r n}
  {m : Match a d (i+1)} {z : Solver.Phase m}

theorem room_of (lo : SlotsInit.stop r n≤p) (hi : p+2*cols r n<2^b) (hr : 0<r) :
    Room b 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt (keybase r n) p r (n+r) := by
  have inv := (SlotsInit.bounds false r n).2.trans lo
  have wt : (First.layout r n).wt+(n+r)≤SlotsInit.stop r n := by
    unfold First.layout SlotsInit.stop Seed.limit Seed.second Seed.first Slots.base
    dsimp
    omega
  have keys : keybase r n+8*(n+r)≤SlotsInit.stop r n := by
    unfold keybase First.layout SlotsInit.stop Seed.limit Seed.second Seed.first Slots.base
    dsimp
    omega
  have iv : SlotsInit.inv false r n+(n+r)≤p := by
    unfold SlotsInit.inv
    unfold Seed.cols at inv ⊢
    omega
  unfold Seed.cols at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,hi.le,iv,wt.trans lo,keys.trans lo⟩

theorem gap_fits (R : Range r n d b) (S : Stamp z) (A : Active m) (j : Solver.Ground n r) :
    Signed.Fits b (z.x (.inl j)-(-z.y (.inl j))) := by
  obtain ⟨x,y⟩ := S.small (.inl j)
  have dx := S.delta
  have I := A.1
  have l : lengthBits r n d-(i+1)+1≤lengthBits r n d := by omega
  have narrow := R.price l
  rw [←envelope_step] at narrow
  have sum := Int.natAbs_sub_le (z.x (.inl j)) (-z.y (.inl j))
  rw [Int.natAbs_neg] at sum
  unfold Signed.Fits
  omega

theorem wt_fits (program : Program) (hd : d+3≤aBits) (ha : a.admissible d) (j : Solver.Ground n r) :
    Signed.Fits (wordBits (Cold.factor program q d aBits) n) ((round m).w j-1) := by
  have init := (Prepare.padded_bound ha.2.2.1 ha.1 j).trans
    (goal_poly ha.2.1 (le_refl ((n+2)^d)))
  have now : ((round m).w j).natAbs≤(n+2)^(d+3) := by
    rw [round_goal]
    exact (Step.signedPrefix_magnitude _ _).trans init
  have cap := now.trans (Nat.pow_le_pow_right (by omega) hd)
  have diff := Int.natAbs_sub_le ((round m).w j) 1
  apply Signed.fits_scratch
  omega

end WMI.Search.LeafCursor.MateTape
