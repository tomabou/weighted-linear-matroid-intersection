import WMI.PivotPatchTrace
import WMI.GXEditStage

/-! # Signed promotion at a single permanent endpoint -/
namespace WMI.PivotCache.Promote
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Search WMI.GX.Net.Physical.Book.Link.Edit

variable {b a n r j g pos k : ℕ} {s t : State b} {i d : Bool}

def ix (g : ℕ) (d : Bool) := 2*g+d.toNat
def addr (a g : ℕ) (d : Bool) := a+4*ix g d
def atKey (s : State b) (a g : ℕ) (d : Bool) := slot s a (ix g d)

def turn (a n g : ℕ) (d : Bool) (s : State b) : Cell b :=
  let x := atKey s a g d
  ⟨Bin.eval .sub x.price (word b (if g<n then 1 else 0)),
    Bin.eval .add (atKey s a g (!d)).priority (word b 1),x.flag⟩

def writes (a n g : ℕ) (d : Bool) (s : State b) :=
  (s.write (word b (addr a g d)) (turn a n g d s).price).write
    (word b (addr a g d+1)) (turn a n g d s).priority

structure Constants (s : State b) (a n : ℕ) : Prop where
  key : s.reg 230=word b a
  labels : s.reg 140=word b n
  one : s.reg 210=word b 1
  eight : s.reg 211=word b 8
  four : s.reg 212=word b 4
  three : s.reg 213=word b 3

def side (d : Bool) : Reg := if d then 203 else 202

def ops (d : Bool) : List Op :=
  [.load 201 163, .alu .mul 202 201 211, .alu .add 202 230 202, .alu .add 203 202 212,
   .alu .lt 204 201 140, .load 205 (side d), .alu .sub 205 205 204,
   .alu .add 207 (side (!d)) 210, .load 206 207, .alu .add 206 206 210,
   .alu .add 208 (side d) 210, .store (side d) 205,.store 208 206]

theorem exec (C : Constants s a n) (p : s.reg 163=word b pos)
    (load : s.mem (word b pos)=word b g) (hg : g < 2^b) (hn : n<2^b) (d : Bool) :
    let t := execute (ops d) s
    t.mem = (writes a n g d s).mem ∧ Constants t a n ∧
    t.reg 163=s.reg 163 ∧ t.reg 165=s.reg 165 ∧ t.reg 141=s.reg 141 ∧
    t.reg 170=s.reg 170 ∧ t.reg 226=s.reg 226 := by
  intro t
  let tag := s.mem (s.reg 163)
  let x := Bin.eval .add (s.reg 230) (Bin.eval .mul tag (s.reg 211))
  let y := Bin.eval .add x (s.reg 212)
  let dst := if d then y else x
  let src := if d then x else y
  have hx : x = word b (a+4*(2*g)) := by
    unfold x tag
    rw [p,load,C.eight,C.key,wMul,wAdd]
    congr 1
    omega
  have hy : y = word b (a+4*(2*g+1)) := by
    unfold y;rw [hx,C.four,wAdd]
    congr 1
  have loc : dst = word b (addr a g d) := by cases d;exact hx;exact hy
  have second : src = word b (addr a g (!d)) := by cases d;exact hy;exact hx
  have lt : Bin.eval .lt tag (s.reg 140) = word b (if g<n then 1 else 0) := by
    unfold tag;rw [p,load,C.labels,Bin.eval,word_exact hg,word_exact hn]
  have mem : t.mem = ((s.write dst (Bin.eval .sub (s.mem dst) (Bin.eval .lt tag (s.reg 140)))).write
      (Bin.eval .add dst (s.reg 210))
      (Bin.eval .add (s.mem (Bin.eval .add src (s.reg 210))) (s.reg 210))).mem := by cases d <;> rfl
  constructor
  · rw [mem,loc,second,lt,C.one,wAdd,wAdd];rfl
  · cases d <;> exact ⟨⟨C.key,C.labels,C.one,C.eight,C.four,C.three⟩,rfl,rfl,rfl,rfl,rfl⟩

private theorem last (hg : g < k) (d : Bool) : addr a g d + 4 ≤ a+8*k := by
  cases d <;> simp only [addr,ix,Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem far (h : g ≠ j ∨ d ≠ i) :
    addr a g d + 4 ≤ addr a j i ∨ addr a j i + 4 ≤ addr a g d := by
  cases d <;> cases i <;> simp [addr,ix] at * <;> omega

theorem writes_frame (h : t.mem=(writes a n g d s).mem) (hg : g<k) (fit : a+8*k ≤ 2^b) :
    Parser.Frame s t a (8*k) := by
  intro z out
  have line := last (a:=a) hg d
  have first : a≤addr a g d := Nat.le_add_right _ _
  have away (w : ℕ) (l : addr a g d≤w) (u : w≤addr a g d+1) : z ≠ word b w := by
    intro eq
    rw [eq,word_exact (by omega)] at out
    omega
  rw [h,writes,State.write_ne _ _ (away _ (by omega) (by omega)),
    State.write_ne _ _ (away _ (by omega) (by omega))]

theorem writes_here (h : t.mem=(writes a n g d s).mem) (hg : g<k) (fit : a+8*k ≤ 2^b) :
    atKey t a g d = turn a n g d s := by
  have line := last (a:=a) hg d
  have ne (u v : ℕ) (hu : u≤3) (hv : v≤3) (huv : u≠v) :
      word b (addr a g d+u) ≠ word b (addr a g d+v) := by
    intro eq
    have E := congrArg Fin.val eq
    rw [word_exact (by omega),word_exact (by omega)] at E
    omega
  change Cell.mk (t.mem (word b (addr a g d))) (t.mem (word b (addr a g d+1)))
    (t.mem (word b (addr a g d+3))) = _
  have n01 : word b (addr a g d) ≠ word b (addr a g d+1) := ne 0 1 (by decide) (by decide) (by decide)
  have n30 : word b (addr a g d+3) ≠ word b (addr a g d) := ne 3 0 (by decide) (by decide) (by decide)
  rw [h,writes,State.write_ne _ _ n01,
    State.write_eq,State.write_eq,
    State.write_ne _ _ (ne 3 1 (by decide) (by decide) (by decide)),
    State.write_ne _ _ n30]
  rfl

theorem writes_other (h : t.mem=(writes a n g d s).mem) (hg : g<k) (hj : j<k)
    (fit : a+8*k ≤ 2^b) (diff : g ≠ j ∨ d ≠ i) : atKey t a j i = atKey s a j i := by
  have ld := last (a:=a) hg d
  have li := last (a:=a) hj i
  have apart := far (a:=a) diff
  have keep (x : ℕ) (lo : addr a j i≤x) (hi : x<addr a j i+4) :
      t.mem (word b x) = s.mem (word b x) := by
    have ne (z : ℕ) (hz : addr a g d≤z) (hu : z≤addr a g d+1) : word b x ≠ word b z := by
      intro eq
      have E := congrArg Fin.val eq
      rw [word_exact (by omega),word_exact (by omega)] at E
      omega
    rw [h,writes,State.write_ne _ _ (ne _ (by omega) (by omega)),
      State.write_ne _ _ (ne _ (by omega) (by omega))]
  change Cell.mk (t.mem (word b (addr a j i))) (t.mem (word b (addr a j i+1)))
    (t.mem (word b (addr a j i+3))) = _
  rw [keep _ (by omega) (by omega),keep (addr a j i+1) (by omega) (by omega),
    keep (addr a j i+3) (by omega) (by omega)]
  rfl

end WMI.PivotCache.Promote
