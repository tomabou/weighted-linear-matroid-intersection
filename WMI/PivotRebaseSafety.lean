import WMI.PivotRebaseFeed
import WMI.CostMachineBounds

/-!
# Price safety carried by the real digit controller

The exponent in the word-size constant is selected before the input.
One local receipt and the changing deficit suffice for induction; no
witness of future prices, edits or pivot counts is passed to the code.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth
open WMI.GX WMI.GX.Net.Priority WMI.Search
variable {F : Type} [Field F] {b q r n d i l : ℕ} {s t : State b}
  {e : F ≃ Fin q} {a : Problem F r n} {ha : a.admissible d}

structure Range (r n d b : ℕ) : Prop where
  top : 2 * First.top r n d + 1 < 2^b
  price : ∀ {l : ℕ}, l ≤ lengthBits r n d → 2*(4*envelope r l+4) < 2^b

theorem Range.original (program : Program) (e : F ≃ Fin q)
    (ha : a.admissible d) {w : ℕ} (hw : d+7 ≤ w) :
    Range r n d (wordBits (Cold.factor program q d w) n) := by
  obtain ⟨_,_,hs,hv,_⟩ := Cold.uniform e a program d w ha.2.1 ha.2.2.1
  refine ⟨(First.capacity ha.1 ha.2.1 ha.2.2.1 ?_ hv).endFit,?_⟩
  · exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by omega : d+6 ≤ w)) _) hs
  intro l hl
  have h := poly ha.2.1 hl
  have bound : 9*(n+2)^(d+5) ≤ (n+2)^w := by
    have h₀ : 3 ≤ n+2 := by have := ha.1;have := ha.2.1;omega
    have h₁ : 9 ≤ (n+2)^2 := (show 9≤3^2 by decide).trans (Nat.pow_le_pow_left h₀ _)
    have h₂ := Nat.mul_le_mul_right ((n+2)^(d+5)) h₁
    rw [←Nat.pow_add] at h₂
    exact h₂.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hp : 0 < (n+2)^(d+5) := by positivity
  have H : Signed.Fits (wordBits (Cold.factor program q d w) n) ((4*envelope r l+4:ℕ):ℤ) :=
    Signed.fits_scratch (by rw [Int.natAbs_natCast];omega)
  simpa only [Signed.Fits,Int.natAbs_natCast] using H

theorem Range.headroom (H : Range r n d b) (hl : l+1 ≤ lengthBits r n d) :
    2*(2*envelope r (l+1)+1+5*r) < 2^b := by
  have h := H.price hl
  rw [←envelope_step] at h ⊢
  omega

def Active (m : Match a d i) :=
  i ≤ lengthBits r n d ∧ MatchSmall m (2*envelope r (lengthBits r n d - i))

theorem active_start (ha : a.admissible d) : Active (Trace.start ha) := by
  refine ⟨le_rfl,?_⟩
  rw [Nat.sub_self,show 2 * envelope r 0 = envelope r 0 by simp [envelope]]
  exact PriceWidth.init ha

theorem Active.room {m : Match a d i} (H : Active m)
    (ha : a.admissible d) (R : Range r n d b) : Room b i m := by
  cases i with
  | zero => trivial
  | succ i =>
    have hlog := (Nat.log2_lt (by unfold First.top goalBound;positivity :
      First.top r n d ≠ 0)).mpr (show First.top r n d < 2^b by have := R.top;omega)
    have hi : i+1 ≤ (First.top r n d).log2+1 := H.1
    have fit := R.price (Nat.sub_le (lengthBits r n d) (i+1))
    refine ⟨by omega,?_,?_,?_⟩
    · intro j
      have h := (Step.signedPrefix_magnitude (Prepare.padded a d j) i).trans
        (Prepare.padded_bound ha.2.2.1 ha.1 j)
      have hd : (goal a d i j).natAbs ≤ First.top r n d := h
      have := R.top
      unfold Signed.Fits
      omega
    · intro j
      have hp := (H.2 j).1
      unfold Signed.Fits
      omega
    · intro j
      have hp := (H.2 j).2
      unfold Signed.Fits
      omega

variable [DecidableEq F] {m : Match a d (i+1)} {out : Solver.Phase m}
    {xs : List (Solver.Phase m × ℕ × List Event)}

private theorem same {u z : Solver.Phase m} {cap : ℕ} {es : List Event}
    (h : u.Commit z cap es) : z.q.labels = u.q.labels := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,_⟩ := h
  exact hl


/-- This local envelope is deliberately valid even for a single
failed refresh in isolation: doubling the accumulated shift pays
for its one-unit edit, since the shift is strictly positive. -/
structure Stamp (u : Solver.Phase m) : Prop where
  labels : u.q.labels = Solver.labels n r
  clock : u.ClockEnvelope (n+r)
  small : u.Small (4*envelope r (lengthBits r n d-(i+1))+1+
    2*(r-u.state.deficit)+2*u.delta)
  delta : u.delta ≤ 5*r

omit [DecidableEq F] in
theorem Stamp.begin (H : Active m) (hr : 0<r) : Stamp (initial m) := by
  have h₁ := Stage.boot_envelope (c:=round m) Solver.cover 0
    (fun e => (H.2 e).1) (fun e => (H.2 e).2)
  have hd : (initial m).state.deficit = r := (round m).initial_deficit
  have ht : (initial m).delta = 0 := rfl
  refine ⟨rfl,Stage.boot_clock _ _ Solver.length.le hr,h₁.1.mono ?_,by omega⟩
  change 2*(2*envelope r (lengthBits r n d-(i+1)))+1+3*(r-(initial m).state.deficit)+(initial m).delta ≤ _
  omega

variable {u z : Solver.Phase m} {cap : ℕ} {es : List Event}

theorem Stamp.hit (S : Stamp u) (hr : 0<r) (h : u.Commit z cap es) : Stamp z := by
  obtain ⟨hd,hδ⟩ := h.same_delta
  have := S.clock.2.1
  have := S.delta
  refine ⟨(same h).trans S.labels,h.top_bound S.clock hr,(h.small S.small).mono ?_,by omega⟩
  omega

theorem Stamp.dark (S : Stamp u) (h : u.Restart z cap es) : Stamp z := by
  obtain ⟨hs,hδ,hl⟩ := h.effects
  have hd : z.state.deficit = u.state.deficit := congrArg Boundary.deficit hs
  have pos : 0<z.state.deficit := by
    by_contra! h'
    have h₀ : u.state.deficit=0 := by omega
    obtain ⟨_,_,_,_,_,⟨j,_,hj,_⟩,_⟩ := h
    rw [Boundary.right_extract h₀] at hj
    cases hj
  have hb := (Nat.le_mul_of_pos_left (z.delta+1) pos).trans z.q.hp.budget
  exact ⟨hl.trans S.labels,h.top_bound S.clock,(h.small S.small).mono (by omega),by omega⟩

theorem Stamp.keep (S : Stamp u) (hr : 0<r) {flag : Word b}
    (next : Twin.Loop.Case u z cap es flag) : Stamp z :=
  next.elim (fun h => S.hit hr h.1) (fun h => S.dark h.1)

omit [DecidableEq F] in
theorem Stamp.paid (S : Stamp u) (hr : 0<r) :
    u.Small (2*envelope r (lengthBits r n d-(i+1)+1)) := by
  rw [←envelope_step]
  exact S.small.mono (by have := S.delta;omega)

omit [DecidableEq F] in
theorem Stamp.visits (S : Stamp u) (hr : 0<r) (R : Range r n d b) (H : Active m) :
    let M := 2*envelope r (lengthBits r n d-(i+1)+1)
    2*(M+1+5*r)<2^b ∧ u.Small M ∧ u.ClockEnvelope u.q.labels.length := by
  have := H.1
  rw [S.labels,Solver.length]
  exact ⟨R.headroom (by omega),S.paid hr,S.clock⟩

omit [DecidableEq F] in
theorem Stamp.advance (S : Stamp u) (hr : 0<r) (H : Active m) (full : u.state.deficit=0) :
    Active (Solver.close m u full) := by
  have := H.1
  have hp := S.paid hr
  rw [show lengthBits r n d-(i+1)+1=lengthBits r n d-i by omega] at hp
  exact ⟨by omega,PriceWidth.finish_small hp⟩

end WMI.PivotCache.Rebase
