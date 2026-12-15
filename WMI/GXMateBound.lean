import WMI.GXMateSweep
import WMI.CostActualPrices

/-!
# No wrap for the scalar mate arithmetic on the actual signed digits

The inputs are bounded by the two-price envelope *after* dead-end
edits. The width depends on original dimensions, not the active keys.
-/
namespace WMI.GX.Solver
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth
open WMI.GX.Net WMI.GX.Net.Priority WMI.RAM WMI.Search

variable {F : Type} [Field F] [DecidableEq F] {r n d i cut l k : ℕ}
    {a : Problem F r n} {m : Match a d (i+1)}

omit [DecidableEq F] in
theorem round_bound (ha : a.admissible d) (e : Ground n r) :
    ((Trace.round m).w e).natAbs ≤ (n+2)^(d+3) := by
  have h := (Prepare.padded_bound ha.2.2.1 ha.1 e).trans
    (goal_poly ha.2.1 (le_refl ((n+2)^d)))
  rw [round_goal,goal,signedPrefix,withSign]
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;>
    exact (Nat.div_le_self _ _).trans h

theorem slack_room (P : Program) (Q : ℕ) (hk : d+7 ≤ k) (hr : r ≤ n)
    (hl : l ≤ lengthBits r n d) {x y wt : ℤ} (m : Bool)
    (hx : x.natAbs ≤ envelope r l+2) (hy : y.natAbs ≤ envelope r l+2)
    (hw : wt.natAbs ≤ (n+2)^(d+3)) :
    5*r+1+(Bits.Mate.len x y wt m).toNat < 2^wordBits (Cold.factor P Q d k) n := by
  let h := 5*r+1+(Bits.Mate.len x y wt m).toNat
  have hm : h ≤ 4*(n+2)^k+1 := by
    have he := PriceWidth.poly hr hl
    have hb : n+2 ≤ (n+2)^(d+5) := by
      simpa using (Nat.pow_le_pow_right (n:=n+2) (by omega) (by omega : 1 ≤ d+5))
    have ht : (n+2)^(d+3) ≤ (n+2)^(d+5) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hv : 4*(n+2)^(d+5) ≤ (n+2)^k := by
      have hg : 4 ≤ (n+2)^2 := by nlinarith
      refine (Nat.mul_le_mul_right _ hg).trans ?_
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    unfold h Bits.Mate.len
    omega
  have fit : Signed.Fits (wordBits (Cold.factor P Q d k) n) (h:ℤ) :=
    Signed.fits_scratch (by simpa using hm)
  rw [Signed.Fits,Int.natAbs_natCast] at fit
  change h < _
  omega

def SafeTape (b : ℕ) {i : ℕ} (m : Match a d (i+1))
    (tape : List (Phase m × ℕ × List Event)) : Prop :=
  ∀ z ∈ tape, ∀ e : Ground n r, ∀ bit : Bool,
    let u := z.1
    let x := u.p.editedLeft u.state z.2.2 u.x
    let y := u.p.editedRight u.state z.2.2 u.y
    5*r+1+(Mate.distance (Trace.round m) x y e bit).toNat < 2^b

theorem tape_room (P : Program) (Q : ℕ) (hk : d+7 ≤ k) (ha : a.admissible d)
    {out : Phase m} {tape : List (Phase m × ℕ × List Event)}
    {full : out.state.deficit = 0} {R : Round m}
    (pay : (boot (Trace.round m) cover cut).Paid tape out full (charges R))
    (hm : MatchSmall m (envelope r l)) (hl : l+(i+1) ≤ lengthBits r n d) :
    MatchSmall R.finish (envelope r (l+1)) ∧
    SafeTape (wordBits (Cold.factor P Q d k) n) m tape := by
  obtain ⟨endBound,allBound⟩ := PriceWidth.step (full:=full) pay.1 ha.1 hm
  refine ⟨by rw [endpoint pay];exact endBound,?_⟩
  intro z hz e bit
  obtain ⟨hx,hy⟩ := (allBound _ hz).2 (.inl e)
  exact slack_room P Q hk ha.2.1 (by omega : l+1 ≤ lengthBits r n d) bit hx hy
    (round_bound (m:=m) ha _)

end WMI.GX.Solver
