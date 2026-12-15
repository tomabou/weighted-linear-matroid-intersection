import WMI.GXDictStage
import WMI.CostFull

/-!
# Charging dictionary reconstruction at actual failed receipts

The quadratic term belongs to Hungarian restarts, not to successful
epochs. It is paid from the scalar matrix volume in the small and
reduced cases, and within the column-volume term in the middle case.
A distinct allowance is included for one lookup and a bit-plane store
per endpoint. This is not a charge for rebuilding matrix layouts.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM WMI.Cost Lane

def allowance (r : ℕ) := queryFee r + 14*planes r + 128
def restartFee (r n : ℕ) := 2*buildFee r + 2*(n+r)*allowance r

theorem build_bound {r : ℕ} (hr : 0 < r) : buildFee r ≤ 200*(r*r) := by
  have hl : (5*r+1).log2 ≤ 5*r+1 :=
    (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le (by omega))).le
  unfold buildFee setupFee scanFee visitFee
  nlinarith [show 1 ≤ r by omega]

theorem allowance_bound {r : ℕ} (hr : 0 < r) : allowance r ≤ 320*logUnit r := by
  have hm : (2*r).log2 < (r+2).log2+1+1 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [pow_succ]
    have := Nat.lt_log2_self (n:=r+2)
    omega
  have := planes_le r
  unfold allowance queryFee logUnit;omega

theorem restart_bound {r n : ℕ} {g : ℝ} (hr : 0 < r) (hn : r ≤ n)
    (hg : 0 ≤ g) (fit : r*r ≤ n ∨ 1 ≤ g) :
    (restartFee r n : ℝ) ≤ 1680*L r*((n:ℝ)+n*r*g) := by
  have h₁ : (buildFee r : ℝ) ≤ 200*((r:ℝ)*r) := by exact_mod_cast build_bound hr
  have h₂ : (allowance r : ℝ) ≤ 320*L r := by unfold L; exact_mod_cast allowance_bound hr
  have hs : (r:ℝ) ≤ n := by exact_mod_cast hn
  have hr2 : (r:ℝ)*r ≤ n+n*(r:ℝ)*g := by
    rcases fit with h|h
    · have : (r:ℝ)*r ≤ n := by exact_mod_cast h
      exact this.trans (le_add_of_nonneg_right (by positivity))
    · exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg r)).trans
        ((le_mul_of_one_le_right (by positivity) h).trans (le_add_of_nonneg_left (by positivity)))
  have sm : (r:ℝ)*r ≤ L r*((n:ℝ)+n*r*g) :=
    hr2.trans (le_mul_of_one_le_left (by positivity) (L_ge _))
  have hm := mul_le_mul (show (n:ℝ)+r ≤ 2*((n:ℝ)+n*r*g) by
    linarith [show 0 ≤ (n:ℝ)*r*g by positivity]) h₂ (by positivity) (by positivity)
  unfold restartFee
  push_cast
  linarith

theorem regime {r n q : ℕ} (hr : 0 < r) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ (r:ℝ)^η/Full.lanes n r q ∧
      (r*r ≤ n+r ∨ 1 ≤ (r:ℝ)^η/Full.lanes n r q) := by
  have hp : 1 ≤ (r:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hr) hη
  unfold Full.lanes
  split
  · rw [div_one]
    exact ⟨by positivity,.inr hp⟩
  · have := L_pos n
    refine ⟨by positivity,.inl ?_⟩
    rw [←sq]
    exact (Nat.pow_le_pow_right hr (by omega : 2 ≤ 3*(q+4))).trans (by omega)

end WMI.GX.Net.Physical.Book.Link.Build

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.GX.Net.Physical.Book.Link.Build

variable {E K F₀ F₁ : Type} [Field K] {r n k : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)}

def rebuilds (tape : List (Receipt c F₀ F₁)) :=
  (tape.filter fun z => !(z.2.2.any (fun e => cost e == .win))).length

variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]

theorem Burst.no_build (run : Burst a tape out) : rebuilds tape = 0 := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    simp [rebuilds,step.2.1] at ih ⊢
    exact ih

variable [Fintype E]

theorem Blocks.rebuilds_eq (u : Blocks a tape out k) : rebuilds tape + 1 = u.size := by
  induction u with
  | last win done => rw [win.no_build];rfl
  | @more a z next out wins tail cap es k win miss rest _ ih =>
    have no : es.any (fun e => cost e == .win) = false := by simpa using miss.2.1
    have h : rebuilds (wins ++ (z,cap,es)::tail) = rebuilds wins+(rebuilds tail+1) := by
      simp [rebuilds,no]
    rw [h,win.no_build,Nat.zero_add,ih,Blocks.size]

theorem Paid.builds {full : out.state.deficit = 0} {q : Statement c n}
    (link : a.Paid tape out full q) : rebuilds tape + 1 = q.steps.size := by
  obtain ⟨_,_,_,D,k,u,len,init,eq,_⟩ := link
  rw [eq]
  exact u.rebuilds_eq

theorem Paid.dictionary_budget {full : out.state.deficit = 0} {q : Statement c n}
    (link : a.Paid tape out full q) {g : ℝ} (hg : 0 ≤ g) (fit : r*r ≤ n ∨ 1 ≤ g) :
    ((rebuilds tape * restartFee r n : ℕ) : ℝ) ≤ 1680*WMI.Cost.L r * WMI.Cost.ledger q.buffers g := by
  have hr := restart_bound q.steps.rankPos q.steps.width hg fit
  have he : (rebuilds tape:ℝ) ≤ q.buffers.fullEvents := by
    have : rebuilds tape ≤ q.buffers.fullEvents := by
      unfold WMI.Cost.Buffers.fullEvents
      change rebuilds tape ≤ 1+2*q.steps.size+_
      have := link.builds;omega
    exact_mod_cast this
  have hw : 0 ≤ WMI.Cost.workEvents q.steps.scale q.paths.paths := by
    unfold WMI.Cost.workEvents WMI.Cost.Scale.mass WMI.Cost.Epochs.mass
    positivity
  have hl := WMI.Cost.L_pos r
  rw [Nat.cast_mul]
  refine (mul_le_mul he hr (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm,WMI.Cost.ledger]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end WMI.GX.Net.Priority.Stage
