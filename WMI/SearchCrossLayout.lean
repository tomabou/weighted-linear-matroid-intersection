import WMI.SearchLanes
import WMI.SearchMask
import WMI.SearchEmitPorts

/-!
# Materialization of first-call lists from a support rectangle

The rectangular support is stripe-major, with all caller rows of
one stripe consecutive. The output is row-major. Each stripe emits
one *computed* length followed by lane numbers in increasing priority.
Unused stripes and zero words yield an empty list. Output length is
not a program input. Only selected bits incur logarithmic work.
-/
namespace WMI.Search.Cross
open WMI.RAM WMI.Search.Lanes

variable {b n p a k q d u : ℕ} {s t y : State b} {xs ys : List ℕ}

abbrev Parts := List (List ℕ)

def chunks (s : State b) (p n : ℕ) : ℕ → Parts
  | 0 => []
  | k+1 => indices (s.mem (word b p)) :: chunks s (p+n) n k

def rows (s : State b) (p n k : ℕ) : ℕ → Parts
  | 0 => []
  | q+1 => chunks s p n k ++ rows s (p+1) n k q

def encode (rs : Parts) := rs.flatMap fun js => js.length :: js
def bits (rs : Parts) := (rs.map List.length).sum

theorem chunks_length (s : State b) (p n k : ℕ) : (chunks s p n k).length = k := by
  induction k generalizing p <;> simp [chunks, *]
theorem rows_length (s : State b) (p n k q : ℕ) : (rows s p n k q).length = q*k := by
  induction q generalizing p <;> simp [rows,chunks_length,Nat.succ_mul,Nat.add_comm, *]
theorem encode_length (rs : Parts) : (encode rs).length = rs.length + bits rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encode,bits,List.flatMap_cons,List.length_append,List.length_cons,
      List.map_cons,List.sum_cons] at *
    omega

theorem write_frame (h : Written s a xs) (fit : a+xs.length < 2^b)
    (fr : ∀ z : Word b, a ≤ z.val → z.val < a+xs.length → t.mem z=s.mem z) :
    Written t a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at fr fit
    rw [Written,fr _ (by rw [word_exact (by omega)]) (by rw [word_exact (by omega)];omega)]
    exact ⟨h.1,ih h.2 (by omega) (fun z hz hi => fr z (by omega) (by omega))⟩

theorem write_append (x : Written s a xs) (y : Written s (a+xs.length) ys) :
    Written s a (xs++ys) := by
  induction xs generalizing a with
  | nil => exact y
  | cons i xs ih =>
    rw [List.length_cons,show a+(xs.length+1)=a+1+xs.length by omega] at y
    exact ⟨x.1,ih x.2 y⟩

def Record (s t : State b) (a : ℕ) (xs : List ℕ) :=
  t.reg 2 = word b (a+xs.length) ∧ Written t a xs ∧ Parser.Frame s t a xs.length

theorem Record.append (x : Record s t a xs) (y' : Record t y (a+xs.length) ys)
    (fit : a+xs.length+ys.length < 2^b) : Record s y a (xs++ys) := by
  obtain ⟨_,xw,xf⟩ := x
  obtain ⟨e,yw,yf⟩ := y'
  rw [Record,List.length_append,← Nat.add_assoc]
  refine ⟨e,write_append (write_frame xw (by omega) (fun z _ hz => yf z (.inl hz))) yw,?_⟩
  intro i hi
  exact (yf i (by omega)).trans (xf i (by omega))

theorem chunks_frame (h : p + k*n < a+n) (fit : a < 2^b)
    (fr : ∀ i : Word b, i.val < a → t.mem i=s.mem i) :
    chunks t p n k = chunks s p n k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at h
    rw [chunks,chunks,fr _ (by rw [word_exact (by omega)];omega),ih (by omega)]

theorem rows_frame (h : p+k*n+q ≤ a+n) (fit : a < 2^b)
    (fr : ∀ i : Word b, i.val < a → t.mem i=s.mem i) (hq : q ≤ n) :
    rows t p n k q = rows s p n k q := by
  induction q generalizing p with
  | zero => rfl
  | succ q ih =>
    rw [rows,rows,ih (by omega) (by omega)]
    suffices chunks t p n k = chunks s p n k by rw [this]
    clear ih
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [Nat.succ_mul] at h
      rw [chunks,chunks,fr _ (by rw [word_exact (by omega)];omega),ih (by omega)]

/-- Save the original mask base and stripe count. Mask.rectangle
only clobbers r0..r7 and advances the mask pointer to the end. -/
def remember : List Op := [.mov 40 0,.mov 41 6,.mov 42 7]
def prepare : List Op := [.mov 1 43,.mov 2 44]
def setup : List Op := [.mov 45 40,.mov 46 41]
def start : List Op := [.mov 47 2,.lit 48 1,.alu .add 2 2 48,.load 0 45]
def finish : List Op :=
  [.alu .sub 49 2 47,.alu .sub 49 49 48,.store 47 49,.alu .add 45 45 7,.alu .sub 46 46 48]
def across : Cmd := .seq (block start) (.seq enumerate (block finish))
def walk : Cmd := .loop 46 across
def step : List Op := [.lit 48 1,.alu .add 40 40 48,.alu .sub 42 42 48]
def row : Cmd := .seq (block setup) (.seq walk (block step))
def allRows : Cmd := .loop 42 row
def code : Cmd := .seq (block remember) (.seq Mask.rectangle (.seq (block prepare) allRows))

def rate (d : ℕ) := 9*(d+1)+11

theorem enumerate_keeps {clocks : ℕ} (run : Exec enumerate s clocks t)
    (j : Reg) (hj : 17 < j.val ∨ j = 7) : t.reg j=s.reg j := by
  have ne (u : Reg) (l : u ≠ 7) (h : u.val ≤ 17) : j ≠ u := by
    rintro rfl;rcases hj with e|e
    · omega
    · contradiction
  apply PivotCache.Move.Preserves.value run
  simp only [enumerate,extract,Lanes.setup,bisect,Lanes.emit,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide) (by decide)

end WMI.Search.Cross
