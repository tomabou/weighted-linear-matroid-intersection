import WMI.SearchClinicProject
import WMI.SearchCutoffPad

/-! # The source price tapes and identity array are paid exactly once -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather

open Machine WMI.Packed.Walk
variable {count top addr maskBase mapL mapR basic fwd inv : ℕ}
variable {keys : ℕ → ℕ}

variable {G : Grid b}

structure View (A : Priority.Stage c F₀ F₁) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (Z : TwinDual.Layout r n) (ρ : Equiv.Perm (Fin r)) (Bk : Twin.Book K r n) (s : State b)
    (a maskBase fwd count : ℕ) (keys : ℕ → ℕ) : Prop where
  survey : Surveys A π Z ρ s a maskBase fwd count keys
  idx : IndexCopy.Index s (off a r n 103) (cols r n) id
  left : Stripe.Pool A false s (off a r n 110) (Numeric.rows Bk Z false)
  right : Stripe.Pool A true s (rightStart a r n) (Numeric.rows Bk Z true)

omit [DecidableEq E] [DecidableEq K] in
theorem left_size (aligned : Twin.Aligned π σ τ Bk A)
    (hv : Stripe.Caller A false v₀) :
    off a r n 110+Numeric.rows Bk Z false v₀*planes r+planes r≤rightStart a r n := by
  have lt : Numeric.rows Bk Z false v₀<r := Numeric.bound Z aligned hv
  have c := Nat.mul_le_mul_right (planes r) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at c
  unfold rightStart;omega

omit [DecidableEq E] [DecidableEq K] in
theorem right_size (aligned : Twin.Aligned π σ τ Bk A)
    (hv : Stripe.Caller A true v₀) :
    rightStart a r n+Numeric.rows Bk Z true v₀*planes r+planes r≤head a r n := by
  have lt : Numeric.rows Bk Z true v₀<cols r n := Numeric.bound Z aligned hv
  have c := Nat.mul_le_mul_right (planes r) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at c
  rw [head_eq];omega

theorem View.keep (Y : View A π Z ρ Bk s a maskBase fwd count keys)
    (aligned : Twin.Aligned π σ τ Bk A) (fit : head a r n<2^b) (length : count≤2*cols r n)
    (fr : ∀ z : Word b, z.val<head a r n → t.mem z=s.mem z) :
    View A π Z ρ Bk t a maskBase fwd count keys := by
  have lo : off a r n 103+cols r n≤head a r n := by unfold head off;omega
  refine ⟨Y.survey.keep (by omega) length
    (fun z => (aligned.tags z).trans_lt (π z).isLt) (fun z hz => fr _ (by omega)),
    ?_,⟨?_⟩,⟨?_⟩⟩
  · intro j hj
    exact (fr _ (by rw [word_exact (by omega)];omega)).trans (Y.idx _ hj)
  · intro v hv z tag i
    have h := left_size (a:=a) (Z:=Z) aligned hv
    exact Gather.lane_keep (Y.left.index _ hv _ tag i)
      (by rw [head_eq];omega) fit fr
  · intro v hv z tag i
    exact Gather.lane_keep (Y.right.index _ hv _ tag i) (right_size aligned hv) fit fr

def fill := Cmd.seq iota (.seq (flood false) (flood true))

def fillCost (r n : ℕ) := 5+6*cols r n +
  ((7+(r*(10*planes r+11)+1))+(6+(cols r n*(10*planes r+11)+1)))

set_option maxHeartbeats 1200000 in
theorem fill_run (L : plan s Z a count maskBase fwd)
    (pin : s.reg 178=word b (SlotsInit.inv false r n))
    (aligned : Twin.Aligned π σ τ Bk A)
    (Y : Surveys A π Z ρ s a maskBase fwd count keys)
    (bound : SlotsInit.inv false r n < 2^b)
    (fit : head a r n<2^b) (length : count≤2*cols r n)
    (small : planes r≤b) (big : 1<b) :
    ∃ t, Exec fill s (fillCost r n) t ∧ Wrote (off a r n 103) (head a r n) s t ∧
      View A π Z ρ Bk t a maskBase fwd count keys := by
  have top := fit
  rw [head_eq] at fit
  have lo : off a r n 103+cols r n ≤ off a r n 110 := by unfold off;omega
  have hi : off a r n 110≤rightStart a r n := Nat.le_add_right _ _
  have low : off a r n 99≤off a r n 103 := by unfold off;omega
  have tags (z) := (aligned.tags z).trans_lt (π z).isLt
  obtain ⟨u,go,idx,fr⟩ := identity L (by omega)
  have up := L.keep (t:=u) (fun i h => fr.pins _ h.2)
  have inv : u.reg 178=word b (SlotsInit.inv false r n) :=
    (fr.pins _ (by unfold Machine.keep;decide)).trans pin
  have first := Y.material.leftTags.keep (t:=u) (e:=off a r n 110) (by omega) (by omega)
    (fun z => by have := tags z;unfold off;omega) (fun z hz => fr.mem _ (.inl (by omega)))
  obtain ⟨v,go₀,fr₀,srcL⟩ := flooded first (left_decodes Z aligned) (pins up inv bound)
    small big (show rightStart a r n<2^b by omega)
  change Wrote (off a r n 110) (rightStart a r n) u v at fr₀
  have vp := up.keep (t:=v) (fun i h => fr₀.pins _ h.2)
  have iv : v.reg 178=word b (SlotsInit.inv false r n) :=
    (fr₀.pins _ (by unfold Machine.keep;decide)).trans inv
  have second := Y.material.rightTags.keep (t:=v) (e:=rightStart a r n) (by omega) (by omega)
    (fun z => by have := tags z;unfold off;omega)
    (fun z hz => (fr₀.mem _ (.inl (by omega))).trans (fr.mem _ (.inl (by omega))))
  obtain ⟨t,go₁,fr₁,srcR⟩ := flooded second (right_decodes Z aligned) (pins vp iv bound)
    small big fit
  rw [←head_eq] at fr₁
  have last := fr₀.seq fr₁ hi (by rw [head_eq];omega)
  have lastLe : rightStart a r n≤head a r n := by rw [head_eq];omega
  have full : Wrote (off a r n 103) (head a r n) s t :=
    ⟨fun i g => (last.pins i g).trans (fr.pins i g),
     fun z hz => (last.mem _ (by omega)).trans (fr.mem _ (by omega))⟩
  have exactCost : 5+6*cols r n=2+(3+6*cols r n) := by omega
  refine ⟨t,?_,full,Y.keep (by omega) length tags (fun z hz => full.mem _ (.inl hz)),
    ?_,⟨?_⟩,srcR⟩
  · rw [fillCost,exactCost]
    exact .seq go (.seq go₀ go₁)
  · intro j hj; exact (last.low (by omega) _ (by omega)).trans (idx _ hj)
  · intro v hv z tag i
    exact Gather.lane_keep (srcL.index _ hv _ tag i) (left_size aligned hv)
      (by omega) (fun z hz => fr₁.mem _ (.inl hz))

end WMI.Search.Build.Band.Clinic
