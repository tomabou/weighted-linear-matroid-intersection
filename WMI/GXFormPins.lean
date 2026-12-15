import WMI.GXFormClose
import WMI.GXRackCount

/-! # A shared register frame and the counted initial pass -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream Rank
open WMI.PivotCache.Bank (Control Controls)

variable {r b n q x a y k z : ℕ} {s t : State b} {F : Bool → ℕ} {c : Cmd}

def localReg (j : Reg) := decide (10≤j.val ∧ j.val≤87 ∨ 110≤j.val ∧ j.val≤121 ∨
    j.val=188 ∨ j.val=190 ∨ j.val=201)

theorem atlas_safe : check localReg Atlas.run = true := by decide
theorem pair_safe : check localReg Plate.Pair.program = true := by decide
theorem source_safe (side : Bool) : check localReg (Plate.both side) = true := by
  cases side <;> decide

theorem held {l : ℕ} (h : Header s r n x a y F k)
    (run : Exec c s l t) (ok : check localReg c = true) :
    Header t r n x a y F k ∧ Controls s t := by
  have fr := frame run ok
  refine ⟨⟨fun p => (fr _ (by cases p <;> decide)).trans (h.args _),
    (fr _ (by decide)).trans h.high,(congrArg Fin.val (fr 1 (by decide))).trans h.lead⟩,?_⟩
  intro j hj
  apply fr
  simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

structure Start (s : State b) (r n x a y : ℕ) (F : Bool → ℕ) (top : ℕ) : Prop where
  rows : s.reg 102 = word b r
  cols : s.reg 140 = word b n
  high : s.reg 226 = word b top
  dest : s.reg 227 = word b x
  price : s.reg 230 = word b a
  left : s.reg 232 = word b (F false)
  right : s.reg 233 = word b (F true)
  weight : s.reg 234 = word b y

variable {E K : Type} {G : Book E K r b}

theorem Fits.board (h : Fits G q x z) : G.labels.length+b < 2^b ∧ 29*r+5 < 2^b := by
  have hb : 4 ≤ b := by have := h.wide;unfold planes at this;omega
  have hb' : 2*b ≤ 2^b := by
    have small := Nat.lt_two_pow_self (n:=b-1)
    rw [show b=(b-1)+1 by omega,pow_succ]
    omega
  have lim := h.room
  unfold Book.limit Book.room at lim
  have cap := h.slots
  unfold Book.time at lim
  omega

theorem openHeader (h : Fits G q x z) (old : Start s r G.labels.length x a y F k) :
    ∃ t l, Exec RackCount.code s l t ∧ l ≤ 42*b+5*G.labels.length+5*r+49 ∧
      Header t r G.labels.length x a y F k ∧ t.mem=s.mem ∧ Controls s t := by
  have lim := h.board
  have small := h.wide.trans_lt Nat.lt_two_pow_self
  obtain ⟨v,l,run,bound,data,mem,hold⟩ := RackCount.execution old.rows old.cols
    (by have := h.wide;unfold planes at this;omega) (by omega)
    (by have := h.aspect;omega) lim.1 small
  refine ⟨v,l,run,bound,⟨?_,(hold _ (by decide)).trans old.high,data.stride⟩,mem,?_⟩
  · intro p
    cases p
    · exact (hold _ (by decide)).trans old.cols
    · exact (hold _ (by decide)).trans old.rows
    · exact (word_round _).symm.trans (congrArg (word b) data.planes)
    · exact (word_round _).symm.trans (congrArg (word b) data.basic)
    · exact (word_round _).symm.trans (congrArg (word b) data.free)
    · exact (word_round _).symm.trans (congrArg (word b) data.width)
    · exact (hold _ (by decide)).trans old.dest
    · exact (hold _ (by decide)).trans old.price
    · exact (hold _ (by decide)).trans old.left
    · exact (hold _ (by decide)).trans old.right
    · exact (hold _ (by decide)).trans old.weight
  · intro j hj
    apply hold
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end WMI.GX.Net.Physical.Book.Link.Build.Form
