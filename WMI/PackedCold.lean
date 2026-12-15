import WMI.Cold
import WMI.PackedRows

/-!
# Packing both complete matrix inputs directly from the cold contract

The input is the same unmodified header/weights/matrix list as in
WMI.Contract. This fixed programme computes its own lane count and packs
all 2r rows; it also preserves the full scalar input. No loop count, width
or input cursor is supplied via a nonzero register at startup.
-/
namespace WMI.Packed.ColdStart
open WMI.RAM WMI.Contract WMI.Packed.Rows

variable {F : Type} {q b r n k : ℕ} {s t : State b}

def header (q : ℕ) : List Op :=
  [.mov 11 205, .mov 12 207, .mov 13 204, .lit 14 q,
   .alu .add 15 203 203, .lit 16 1, .lit 17 0, .mov 18 205]

def shift : List Op := [.alu .shr 18 18 16, .alu .add 17 17 16]
def digits : Cmd := .loop 18 (block shift)
def program (q : ℕ) : Cmd :=
  .seq (block Cold.boot) (.seq (block (header q)) (.seq digits Rows.table))

private def bits (x : ℕ) := if x = 0 then 0 else Nat.log2 x + 1

private theorem bits_succ {x : ℕ} (hx : 0 < x) : bits x = bits (x/2) + 1 := by
  by_cases h : 2 ≤ x
  · unfold bits
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.log2_def x,ite_eq_left h]
  · rw [show x = 1 by omega]
    decide

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem digit_exec {x : ℕ} (hx : x < 2^b) (hb : 1 < b)
    (ht : s.reg 18 = word b x) (hk : s.reg 17 = word b k) (ho : s.reg 16 = word b 1) :
    ∃ t, Exec digits s (1+4*bits x) t ∧ t.mem = s.mem ∧ t.reg 17 = word b (k + bits x) := by
  induction x using Nat.strong_induction_on generalizing s k with
  | h x ih =>
    by_cases he : x = 0
    · subst x
      exact ⟨s, .stop ht, rfl, hk⟩
    have hp : 0 < x := by omega
    let u := execute shift s
    have hne : s.reg 18 ≠ word b 0 := by
      rw [ht]
      intro e
      have g := congrArg Fin.val e
      rw [word_exact hx, word_exact (show 0 < 2^b by omega)] at g
      omega
    have h₁ : u.reg 18 = word b (x/2) := by
      change Bin.eval .shr (s.reg 18) (s.reg 16) = _
      rw [ht,ho,Bin.eval,word_exact (show 1 < 2^b by omega),ite_eq_left hb,
        word_exact hx,Nat.shiftRight_eq_div_pow,Nat.pow_one]
    have h₂ : u.reg 17 = word b (k+1) := by
      change Bin.eval .add (s.reg 17) (s.reg 16) = _
      rw [hk,ho,add]
    obtain ⟨t,he,hm,hv⟩ := ih (x/2) (by omega) (by omega) h₁ h₂ ho
    rw [bits_succ hp, show 1+4*(bits (x/2)+1) =
      1+shift.length+1+(1+4*bits (x/2)) by simp [shift]; omega,
      show k+(bits (x/2)+1)=k+1+bits (x/2) by omega]
    exact ⟨t,.more hne (block_exec _ _) he,hm,hv⟩

def steps (q r n : ℕ) :=
  9 + (8 + ((1 + 4*logUnit n) + ticks (2*r) n q (logUnit n))) + 1

theorem steps_le (hr : 0 < r) (hn : 0 < n) :
    steps q r n ≤ 32 + r*n*(44+q*40) := by
  have hp : 0 < logUnit n := Nat.succ_pos _
  have h := ticks_le (q := q) (rows := 2*r) hp hn
  have hL : logUnit n ≤ n+3 := by
    unfold logUnit
    have := Nat.log2_le_self (n+2)
    omega
  have hrn : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
  unfold steps
  rw [show r*n*(44+q*40) = 2*r*n*(20+q*20)+4*(r*n) by ring]
  omega

/-- Plane address of a matrix entry: rows of the left matrix precede
the right matrix. The bit within the returned word is j % logUnit n. -/
def plane (q r n i j z : ℕ) :=
  Cold.scratch r n + i * stride n q (logUnit n) + j / logUnit n * q + z

def readAt (q r n i j z : ℕ) (t : State b) : Prop :=
  (t.mem (word b (plane q r n i j z))).val.testBit (j%logUnit n) = true

def Matches (e : F → Fin q) (a : Problem F r n) (t : State b) : Prop :=
  (∀ i : Fin r, ∀ j : Fin n, ∀ z : Fin q,
    readAt q r n i.val j.val z.val t ↔ e (a.left i j) = z) ∧
  (∀ i : Fin r, ∀ j : Fin n, ∀ z : Fin q,
    readAt q r n (r+i.val) j.val z.val t ↔ e (a.right i j) = z)

theorem run (e : F → Fin q) (a : Problem F r n)
    (hcap : Cold.scratch r n + 2*r * stride n q (logUnit n) < 2^b)
    (hrows : 2*r < 2^b) (hq : q < 2^b) (hspan : (program q).span < 2^b) :
    ∃ t, RAM.run (compile (program q)) (steps q r n) (word b 0)
      (initial (inputWords e a)) = some t ∧
      Matches e a t ∧
      ∀ x : Word b, x.val < Cold.scratch r n →
        t.mem x = (initial (b := b) (inputWords e a)).mem x := by
  let s : State b := initial (inputWords e a)
  have hw : Cold.scratch r n < 2^b := by omega
  have h₀ : n+2 < 2^b := by unfold Cold.scratch Cold.right Cold.left at hw; omega
  have hb : 1 < b := by
    by_contra h
    have ht := Nat.pow_le_pow_right (n := 2) (by decide) (show b ≤ 1 by omega)
    omega
  obtain ⟨hboot, hs⟩ := Cold.boot_correct e a hw.le
  let u := execute (header q) (execute Cold.boot s)
  have h₁ : u.reg 18 = word b (n+2) := by
    rw [Nat.add_comm]
    exact hs.baseL
  have h₂ : u.reg 15 = word b (2*r) := by
    change Bin.eval .add ((execute Cold.boot s).reg 203) ((execute Cold.boot s).reg 203) = _
    rw [Nat.two_mul]
    exact (congrArg₂ (Bin.eval .add) hs.rows hs.rows).trans (add _ _)
  have hu : bits (n+2) = logUnit n := by simp [bits, logUnit]
  obtain ⟨v,hv,hm,hL⟩ := digit_exec (s := u) (k := 0) h₀ hb h₁ rfl rfl
  rw [hu] at hv hL
  rw [Nat.zero_add] at hL
  have hr : Ready v (Cold.left n) (Cold.scratch r n) n (2*r) q (logUnit n) :=
    ⟨(saved hv 11 (by decide)).trans hs.baseL, (saved hv 12 (by decide)).trans hs.work,
      (saved hv 13 (by decide)).trans hs.cols, saved hv 14 (by decide),
      (saved hv 15 (by decide)).trans h₂,saved hv 16 (by decide),hL⟩
  have hsrc : Cold.left n + 2*r*n ≤ Cold.scratch r n := by
    unfold Cold.scratch Cold.right
    exact le_of_eq (by ring)
  have hlen : logUnit n ≤ b := (Nat.log2_lt (by omega : n+2 ≠ 0)).mpr h₀
  obtain ⟨t,ht,hout,hbit⟩ := table_exec hr hq (Nat.succ_pos _) hlen hsrc hcap.le
    (by omega) hrows
  have he : Exec (program q) s
      (9+(8+((1+4*logUnit n)+ticks (2*r) n q (logUnit n)))) t :=
    .seq hboot (.seq (block_exec _ _) (.seq hv ht))
  have hmem : v.mem = s.mem := hm
  refine ⟨t,he.run_compile hspan,⟨?_,?_⟩,fun x hx => (hout x (Or.inl hx)).trans (congrFun hmem x)⟩
  · intro i j z
    unfold readAt plane
    rw [hbit i.val (by omega) j.val j.isLt z.val z.isLt, hmem,
      show Cold.left n+i.val*n+j.val=Cold.left n+Cold.cell i j by rw [Cold.cell,Nat.add_assoc]]
    have hc := Cold.cell_lt i j
    have haddr : Cold.left n + Cold.cell i j < 2^b := by unfold Cold.scratch Cold.right at hw; omega
    simp only [s, initial, State.start, word_exact haddr, Cold.left_cell, Option.getD_some]
    rw [Fin.ext_iff, word_exact ((e _).isLt.trans hq), word_exact (z.isLt.trans hq), Fin.ext_iff]
  · intro i j z
    unfold readAt plane
    rw [hbit (r+i.val) (by omega) j.val j.isLt z.val z.isLt, hmem,
      show Cold.left n+(r+i.val)*n+j.val=Cold.right r n+Cold.cell i j by
        unfold Cold.right Cold.cell; ring]
    have hc := Cold.cell_lt i j
    have haddr : Cold.right r n + Cold.cell i j < 2^b := by unfold Cold.scratch at hw; omega
    simp only [s, initial, State.start, word_exact haddr, Cold.right_cell, Option.getD_some]
    rw [Fin.ext_iff, word_exact ((e _).isLt.trans hq), word_exact (z.isLt.trans hq), Fin.ext_iff]

theorem arena (hr : r ≤ n) :
    2*r * stride n q (logUnit n) ≤ (n+2)^(q+4) := by
  have h₁ : 2*r * stride n q (logUnit n) ≤ 2*n*(n*q) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_right _ (parts_le (Nat.succ_pos _)))
  have h₂ : n*n ≤ (n+2)^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : q ≤ (n+2)^q := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) q)
  have h₄ : 2 ≤ (n+2)^2 := (show 2 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  have h := Nat.mul_le_mul h₃ (Nat.mul_le_mul h₄ h₂)
  rw [← Nat.pow_add,← Nat.pow_add] at h
  exact h₁.trans ((le_of_eq (by ring : 2*n*(n*q)=q*(2*(n*n)))).trans h)

/-- Both representations are packed by one finite program on the same
cold input as in the end-to-end statement. Every scalar input word
is preserved. The word length is fixed before seeing the data. -/
theorem uniform (e : F → Fin q) (a : Problem F r n) (d : ℕ)
    (hr : 0 < r) (hrn : r ≤ n) (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) :
    let p := compile (program q)
    let b := wordBits (Cold.factor p q d (q+4)) n
    let data := inputWords e a
    legalCode b p ∧ data.length ≤ 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
    steps q r n ≤ 32 + r*n*(44+q*40) ∧
    ∃ t, RAM.run p (steps q r n) (word b 0) (initial data) = some t ∧
      Matches e a t ∧ ∀ x : Word b, x.val < Cold.scratch r n →
        t.mem x = (initial (b := b) data).mem x := by
  intro p b data
  obtain ⟨legal,size,cap,hv,hq⟩ := Cold.uniform e a p d (q+4) hrn hw
  have fit : Cold.scratch r n + 2*r*stride n q (logUnit n) < 2^b :=
    (Nat.add_le_add_left (arena hrn) _).trans_lt cap
  have hs : (program q).span < 2^b := by
    have hl := legal.1
    unfold p at hl
    rw [compile_length] at hl
    exact Nat.lt_of_succ_lt hl
  have rows : 2*r < 2^b := by
    have hmul : r ≤ r*n := by simpa using Nat.mul_le_mul_left r (show 1 ≤ n by omega)
    unfold Cold.scratch Cold.right Cold.left at fit
    omega
  exact ⟨legal, by unfold data; rw [size]; omega,hv,steps_le hr (by omega), run e a fit rows hq hs⟩

end WMI.Packed.ColdStart
