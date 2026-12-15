import WMI.Contract

/-!
# Cold Word-RAM interface for arbitrary rank

The contract's flat list really can be read with a fixed program, including
the two row-major matrices. No indexing or multidimensional input primitive
is used. These lemmas also give the uniform code/data width obligations for
any eventual solver, leaving the algorithm responsible for its dynamic
address bounds, correctness and instruction count.
-/
namespace WMI.Cold

open WMI.RAM WMI.Contract

variable {F : Type} {q b r n : Nat} (e : F → Fin q) (a : Problem F r n)

/-- Offsets (in words) of the left, right and first scratch regions. -/
def left (n : Nat) := 2+n
def right (r n : Nat) := left n + r*n
def scratch (r n : Nat) := right r n + r*n

def cell (i : Fin r) (j : Fin n) := i.val * n + j.val

theorem cell_lt (i : Fin r) (j : Fin n) : cell i j < r*n :=
  Address.digit_lt i.isLt j.isLt

theorem cell_inj {i k : Fin r} {j l : Fin n} (h : cell i j = cell k l) : i = k ∧ j = l :=
  let z := Address.digit_inj j.isLt l.isLt h
  ⟨Fin.ext z.1, Fin.ext z.2⟩

theorem matrix_length (M : Matrix (Fin r) (Fin n) F) :
    (matrixWords e M).length = r*n := by
  induction r with
  | zero => simp [matrixWords]
  | succ r ih =>
    rw [matrixWords, List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn]
    have h := ih (Matrix.of (fun i j => M i.succ j))
    rw [Nat.succ_mul, Nat.add_comm]
    exact congrArg (· + n) h

theorem matrix_cell (M : Matrix (Fin r) (Fin n) F) (i : Fin r) (j : Fin n) :
    (matrixWords e M)[cell i j]? = some (e (M i j)).val := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rw [matrixWords, List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      rw [List.getElem?_append_left (by simp [cell])]
      simp [cell]
    | succ i =>
      have u : cell i.succ j = n + cell i j := by
        simp only [cell, Fin.val_succ, Nat.succ_mul]; omega
      rw [u, List.getElem?_append_right (by rw [List.length_ofFn]; omega),
        List.length_ofFn, Nat.add_sub_cancel_left]
      exact ih (Matrix.of (fun k l => M k.succ l)) i

theorem length : (inputWords e a).length = scratch r n := by
  simp only [inputWords, List.length_append, List.length_ofFn, matrix_length]
  rfl

theorem header : (inputWords e a)[0]? = some r ∧ (inputWords e a)[1]? = some n := by
  constructor <;> rfl

theorem weight_cell (j : Fin n) :
    (inputWords e a)[2+j.val]? = some (encodeInt (a.weight j)) := by
  rw [inputWords, List.getElem?_append_left (by simp only [List.length_append,
       List.length_ofFn, matrix_length, List.length_cons, List.length_nil]; omega),
      List.getElem?_append_left (by simp only [List.length_append,
       List.length_ofFn, List.length_cons, List.length_nil]; omega),
      List.getElem?_append_right (by simp), List.length_cons, List.length_cons,
      List.length_nil, Nat.add_sub_cancel_left]
  simp

theorem left_cell (i : Fin r) (j : Fin n) :
    (inputWords e a)[left n + cell i j]? = some (e (a.left i j)).val := by
  have hc := cell_lt i j
  rw [inputWords, List.getElem?_append_left (by simp only [List.length_append, left,
       List.length_ofFn, matrix_length, List.length_cons, List.length_nil]; omega),
      List.getElem?_append_right (by simp only [List.length_append, left,
       List.length_ofFn, List.length_cons, List.length_nil]; omega),
      List.length_append, List.length_ofFn, List.length_cons, List.length_cons, List.length_nil]
  unfold left
  rw [Nat.add_sub_cancel_left, matrix_cell]

theorem right_cell (i : Fin r) (j : Fin n) :
    (inputWords e a)[right r n + cell i j]? = some (e (a.right i j)).val := by
  rw [inputWords, List.getElem?_append_right (by simp only [List.length_append, right, left,
       List.length_ofFn, matrix_length, List.length_cons, List.length_nil]; omega),
      List.length_append, List.length_append, List.length_ofFn, matrix_length,
      List.length_cons, List.length_cons, List.length_nil]
  unfold right left
  rw [Nat.add_sub_cancel_left, matrix_cell]

theorem zero_region (addr : Word b) (h : scratch r n ≤ addr.val) :
    (initial (inputWords e a)).mem addr = word b 0 := by
  unfold initial State.start
  simp only [List.getElem?_eq_none (by rwa [length] : (inputWords e a).length ≤ addr.val)]
  rfl

theorem value_fits {d : Nat} (h : ∀ j, (a.weight j).natAbs ≤ (n+2)^d)
    (hr : r ≤ n) (hq : q ≤ 2^b) (hp : (n+2)^(d+4) < 2^b) :
    (inputWords e a).length < 2^b ∧ ∀ x ∈ inputWords e a, x < 2^b := by
  have h2 : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2
  have hh : 4*(n+2)^2 ≤ (n+2)^(d+4) := by
    apply (Nat.mul_le_mul_right _ h2).trans
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hwt : 4*(n+2)^d ≤ (n+2)^(d+4) := by
    apply (Nat.mul_le_mul_right _ h2).trans
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hlen : scratch r n < 2^b := by
    unfold scratch right left
    have : r*n ≤ n*n := Nat.mul_le_mul_right n hr
    nlinarith
  rw [length]
  refine ⟨hlen, ?_⟩
  unfold scratch right left at hlen
  intro x hx
  simp only [inputWords, matrixWords, List.mem_append, List.mem_ofFn,
    List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (((h' | h') | ⟨j, rfl⟩) | ⟨_, ⟨i, rfl⟩, hx⟩) | ⟨_, ⟨i, rfl⟩, hx⟩
  · omega
  · omega
  · have := encodeInt_le (a.weight j)
    have := h j
    have : 0 < (n+2)^d := Nat.pow_pos (by omega)
    omega
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact lt_of_lt_of_le (e _).isLt hq
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact lt_of_lt_of_le (e _).isLt hq

/-- The constant in the logarithmic word size. In particular, the scratch
exponent is fixed independently of the input. -/
def factor (p : Program) (q d k : Nat) : Nat :=
  overhead p + (max d k + 4 + 1) + (q.log2 + 1)

theorem factor_pos (p : Program) (q d k : Nat) : 0 < factor p q d k := by
  unfold factor
  omega

/-- A single width accommodates the entire flat text with all constants,
every cold input cell, and an additional (n+2)^k-cell scratch arena.
This is independent of how the program uses those cells. -/
theorem uniform (p : Program) (d k : Nat) (hr : r ≤ n)
    (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) :
    let b := wordBits (factor p q d k) n
    legalCode b p ∧ (inputWords e a).length = scratch r n ∧
    scratch r n + (n+2)^k < 2^b ∧ (∀ x ∈ inputWords e a, x < 2^b) ∧ q < 2^b := by
  intro b
  let L := max d k + 4
  have hw' : width p L n ≤ b := by
    apply (width_bounds p L n).2.trans
    unfold b wordBits factor logUnit L
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h : 2 ^ width p L n ≤ 2^b := Nat.pow_le_pow_right (by decide) hw'
  have hq : q < 2^b := by
    apply (Nat.lt_log2_self (n := q)).trans_le
    apply Nat.pow_le_pow_right (by decide)
    unfold b wordBits factor
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcap := (poly_fits p L n).trans_le h
  have hlarge : (n+2)^L + (n+2)^L < 2^b := by
    apply Nat.lt_of_le_of_lt _ hcap
    rw [Nat.pow_succ, ← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpp : (n+2)^(d+4) ≤ (n+2)^L := Nat.pow_le_pow_right (by omega) (by unfold L; omega)
  have hpk : (n+2)^k ≤ (n+2)^L := Nat.pow_le_pow_right (by omega) (by unfold L; omega)
  obtain ⟨_, hv⟩ := value_fits e a hw hr hq.le (by omega : (n+2)^(d+4) < 2^b)
  have hs : scratch r n ≤ (n+2)^L := by
    have h2 : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2
    have hh : 4*(n+2)^2 ≤ (n+2)^L := by
      apply (Nat.mul_le_mul_right _ h2).trans
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by unfold L; omega)
    unfold scratch right left
    have : r*n ≤ n*n := Nat.mul_le_mul_right n hr
    nlinarith
  refine ⟨⟨?_, ?_⟩, length e a, by omega, hv, hq⟩
  · exact lt_of_le_of_lt (Nat.le_max_left _ _) ((text_fits p L n).trans_le h)
  intro op ho
  have hh := ((constants_fit ho L n).1).trans_le h
  cases op with
  | scalar z => cases z <;> first | exact hh | trivial
  | jz _ _ | jump _ => exact hh
  | halt => trivial

/-! ## Native instructions for exact random access -/

/-- Registers 200,201,202 are 0,1,2; 203,204 hold r,n; 205,206,207
point to the matrices and scratch respectively. 208 contains r*n.
209,210 are arguments i,j for the matrix reader.
211,212,213 are the returned weight, left and right symbols.
214 and 215 are scratch. -/
def boot : List Op :=
  [.lit 200 0, .lit 201 1, .lit 202 2, .load 203 200, .load 204 201,
   .alu .add 205 202 204, .alu .mul 208 203 204,
   .alu .add 206 205 208, .alu .add 207 206 208]

def read : List Op :=
  [.alu .add 214 202 210, .load 211 214,
   .alu .mul 214 209 204, .alu .add 214 214 210,
   .alu .add 215 205 214, .load 212 215,
   .alu .add 215 206 214, .load 213 215]

/-- The unmodified cold image and all header registers. -/
structure Ready (s : State b) : Prop where
  memory : s.mem = (initial (b := b) (inputWords e a)).mem
  zero : s.reg 200 = word b 0
  one : s.reg 201 = word b 1
  two : s.reg 202 = word b 2
  rows : s.reg 203 = word b r
  cols : s.reg 204 = word b n
  baseL : s.reg 205 = word b (left n)
  baseR : s.reg 206 = word b (right r n)
  work : s.reg 207 = word b (scratch r n)
  area : s.reg 208 = word b (r*n)

private theorem add (x y : Nat) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : Nat) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

theorem boot_correct (fit : scratch r n ≤ 2^b) :
    let s := initial (b := b) (inputWords e a)
    Exec (block boot) s 9 (execute boot s) ∧ Ready e a (execute boot s) := by
  intro s
  unfold scratch right left at fit
  have h₀ : s.mem (word b 0) = word b r := by
    simp only [s, initial, State.start, word_exact (by omega : 0 < 2^b), (header e a).1]
    rfl
  have h₁ : s.mem (word b 1) = word b n := by
    simp only [s, initial, State.start, word_exact (by omega : 1 < 2^b), (header e a).2]
    rfl
  have hL : Bin.eval .add (word b 2) (s.mem (word b 1)) = word b (left n) := by
    rw [h₁, add]; rfl
  have hA : Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)) = word b (r*n) := by
    rw [h₀, h₁, mul]
  have hR : Bin.eval .add ((execute boot s).reg 205) ((execute boot s).reg 208) =
      word b (right r n) := by
    have ha : (execute boot s).reg 205 = word b (left n) := hL
    have hb : (execute boot s).reg 208 = word b (r*n) := hA
    rw [ha, hb, add]; rfl
  have hS : Bin.eval .add ((execute boot s).reg 206) ((execute boot s).reg 208) =
      word b (scratch r n) := by
    have ha : (execute boot s).reg 206 = word b (right r n) := hR
    have hb : (execute boot s).reg 208 = word b (r*n) := hA
    rw [ha, hb, add]; rfl
  exact ⟨block_exec boot _, rfl, rfl, rfl, rfl, h₀, h₁, hL, hR, hS, hA⟩

theorem read_correct {s : State b} (hs : Ready e a s)
    (fit : scratch r n ≤ 2^b) (i : Fin r) (j : Fin n)
    (hi : s.reg 209 = word b i.val) (hj : s.reg 210 = word b j.val) :
    let t := execute read s
    Exec (block read) s 8 t ∧ Ready e a t ∧
    t.reg 211 = word b (encodeInt (a.weight j)) ∧
    t.reg 212 = word b (e (a.left i j)).val ∧ t.reg 213 = word b (e (a.right i j)).val := by
  intro t
  have hw : Bin.eval .add (s.reg 202) (s.reg 210) = word b (2+j.val) := by
    rw [hs.two, hj, add]
  let aij := Bin.eval .add (Bin.eval .mul (s.reg 209) (s.reg 204)) (s.reg 210)
  have hc : aij = word b (cell i j) := by
    unfold aij
    rw [hi, hj, hs.cols, mul, add]; rfl
  have hL : Bin.eval .add (s.reg 205) aij = word b (left n + cell i j) := by
    rw [hs.baseL, hc, add]
  have hR : Bin.eval .add (s.reg 206) aij = word b (right r n + cell i j) := by
    rw [hs.baseR, hc, add]
  refine ⟨block_exec read _, ⟨hs.memory, hs.zero, hs.one, hs.two, hs.rows,
    hs.cols, hs.baseL, hs.baseR, hs.work, hs.area⟩, ?_⟩
  change s.mem (Bin.eval .add (s.reg 202) (s.reg 210)) = _ ∧
    s.mem (Bin.eval .add (s.reg 205) aij) = _ ∧ s.mem (Bin.eval .add (s.reg 206) aij) = _
  rw [hw, hL, hR, hs.memory]
  have hc' := cell_lt i j
  have hw' : 2+j.val < 2^b := by unfold scratch right left at fit; omega
  have hL' : left n + cell i j < 2^b := by unfold scratch right at fit; omega
  have hR' : right r n + cell i j < 2^b := by unfold scratch at fit; omega
  simp only [initial, State.start, word_exact hw', word_exact hL', word_exact hR',
    weight_cell, left_cell, right_cell, Option.getD_some, and_self]

/-- An unconditional cold-start run on general matrices. The returned
state has all base pointers, not an answer to the optimization problem. -/
theorem cold_start (d k : Nat) (hr : r ≤ n) (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) :
    let p := compile (block boot)
    let b := wordBits (factor p q d k) n
    let data := inputWords e a
    legalCode b p ∧ data.length + (n+2)^k < 2^b ∧ (∀ x ∈ data, x < 2^b) ∧
    ∃ s : State b, run p 10 (word b 0) (initial data) = some s ∧ Ready e a s ∧
      (∀ x : Word b, scratch r n ≤ x.val → s.mem x = word b 0) ∧
      (∀ i : Fin r, ∀ j : Fin n,
        let u := (s.put 209 (word b i.val)).put 210 (word b j.val)
        ∃ t : State b, Exec (block read) u 8 t ∧ Ready e a t ∧
          (t.reg 211).val = encodeInt (a.weight j) ∧
          (t.reg 212).val = (e (a.left i j)).val ∧
          (t.reg 213).val = (e (a.right i j)).val) := by
  intro p b data
  obtain ⟨legal, size, cap, hv, hq⟩ := uniform e a p d k hr hw
  have hcap : scratch r n ≤ 2^b := Nat.le_trans (Nat.le_add_right _ _) cap.le
  have fit : (block boot).span < 2^b := by
    have hp := legal.1
    unfold p at hp
    rw [compile_length] at hp
    exact Nat.lt_of_succ_lt hp
  obtain ⟨step, ready⟩ := boot_correct e a hcap
  refine ⟨legal, by unfold data; rwa [size], hv, _, step.run_compile fit, ready, ?_, ?_⟩
  · intro x hx
    rw [ready.memory]
    exact zero_region e a x hx
  · intro i j u
    have init : Ready e a u := ⟨ready.memory, ready.zero, ready.one, ready.two, ready.rows,
      ready.cols, ready.baseL, ready.baseR, ready.work, ready.area⟩
    obtain ⟨run', post, w, l, z⟩ := read_correct e a init hcap i j rfl rfl
    refine ⟨_, run', post, ?_, ?_, ?_⟩
    · rw [w]
      apply word_exact
      apply hv
      exact List.mem_of_getElem? (weight_cell e a j)
    · rw [l]
      exact word_exact (lt_trans (e _).isLt hq)
    · rw [z]
      exact word_exact (lt_trans (e _).isLt hq)
end WMI.Cold
