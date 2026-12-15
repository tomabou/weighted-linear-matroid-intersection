import WMI.SearchTrialRecord
import WMI.PivotIndexLine

/-!
# Gathering packed prices for the actual selected rows

A source has one broadcast price packet, indexed by its Step physical
slot. A target stripe has a live-lane word followed by price planes.
This pass emits exactly the right pair order for the signed comparison:
basic first, so the order of the two words flips in the reverse block.
No expanded list of field nonzeros or successful hits is read.
-/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Trials
variable {b a n k i j w p c d l z r u : ℕ} {s t v : State b} {side : Bool}
variable {ids : ℕ → ℕ}

def first (side : Bool) (x y : Word b) := if side then y else x

def copy : List Op := [.load 84 83,.load 85 81,.alu .add 83 83 77,
   .alu .add 81 81 77,.alu .sub 82 82 77]
def seqRegs (side : Bool) : List Reg := if side then [85,84] else [84,85]
def pair (side : Bool) := Cmd.seq (block copy) (block (store 76 77 (seqRegs side)))
def prices (side : Bool) := Cmd.loop 82 (pair side)
def rowStart : List Op :=
  [.mov 81 73,.mov 82 75,.load 83 78,.alu .mul 83 83 75,.alu .add 83 70 83,
   .store 76 80,.alu .add 76 76 77,.alu .add 78 78 77,.alu .sub 79 79 77]
def row (side : Bool) := Cmd.seq (block rowStart) (prices side)
def rows (side : Bool) := Cmd.loop 79 (row side)
def stripeStart : List Op := [.mov 78 71,.mov 79 72,.load 80 73,.alu .add 73 73 77]
def stripeEnd : List Op := [.alu .add 73 73 75,.alu .sub 74 74 77]
def stripe (side : Bool) := Cmd.seq (block stripeStart) (.seq (rows side) (block stripeEnd))
def code (side : Bool) := Cmd.loop 74 (stripe side)

def Both (side : Bool) (s : State b) (d : ℕ) (x y : Word b) :=
  s.mem (word b d)=first side x y ∧ s.mem (word b (d+1))=first side y x

structure Pins (s : State b) (p c w d : ℕ) : Prop where
  a : s.reg 83=word b p
  b' : s.reg 81=word b c
  width : s.reg 82=word b w
  out : s.reg 76=word b d
  one : s.reg 77=word b 1

theorem single (side : Bool) (h : Pins s p c (w+1) d)
    (fit : d+2 < 2^b) (width : w+1<2^b) :
    ∃ t, Exec (pair side) s 9 t ∧ Pins t (p+1) (c+1) w (d+2) ∧
      Parser.Frame s t d 2 ∧ Both side t d (s.mem (word b p)) (s.mem (word b c)) := by
  let v := execute copy s
  let x := s.mem (word b p)
  let y := s.mem (word b c)
  have f : v.reg 84=x := by
    change s.mem (s.reg 83)=_
    rw [h.a]
  have g : v.reg 85=y := by
    change s.mem (s.reg 81)=_
    rw [h.b']
  have val : Values v (seqRegs side) [(first side x y).val,(first side y x).val] := by
    cases side <;> simp [seqRegs,Values,first,f,g]
  have addr : v.reg 76=word b d := h.out
  have unit : v.reg 77=word b 1 := h.one
  obtain ⟨data,frame,last,keep⟩ := store_exec val addr unit (by decide)
    (by cases side <;> decide) fit
  have pa : v.reg 83=word b (p+1) := by
    change Bin.eval .add (s.reg 83) (s.reg 77)=_
    rw [h.a,h.one,Parser.add]
  have pc : v.reg 81=word b (c+1) := by
    change Bin.eval .add (s.reg 81) (s.reg 77)=_
    rw [h.b',h.one,Parser.add]
  have ct : v.reg 82=word b w := by
    change Bin.eval .sub (s.reg 82) (s.reg 77)=_
    rw [h.width,h.one,Parser.sub (by omega) width,Nat.add_sub_cancel]
  have go := Exec.seq (block_exec copy s) (block_exec (store 76 77 (seqRegs side)) v)
  rw [show copy.length+(store 76 77 (seqRegs side)).length=9 by cases side <;> rfl] at go
  refine ⟨_,go,⟨(keep _ (by decide)).trans pa,(keep _ (by decide)).trans pc,
    (keep _ (by decide)).trans ct,last,(keep _ (by decide)).trans unit⟩,frame,
    data.1.trans (word_round _),data.2.1.trans (word_round _)⟩

theorem prices_saved (go : Exec (prices side) s k t) (r : Reg)
    (hr : r.val<76 ∨ 76 < r.val ∧ r.val<81 ∨ 85 < r.val) : t.reg r=s.reg r := by
  apply PivotCache.Move.Preserves.value go
  cases side <;> simp only [prices,pair,block,copy,store,seqRegs,Bool.false_eq_true,
    ite_false,ite_true,PivotCache.Move.Preserves]
  all_goals repeat' first | constructor | rintro rfl;revert hr;decide

def PairSet (side : Bool) (s t : State b) (p c w d : ℕ) :=
  ∀ i < w, Both side t (d+2*i) (s.mem (word b (p+i))) (s.mem (word b (c+i)))

theorem prices_exec (side : Bool) (h : Pins s p c w d)
    (fit : d+2*w < 2^b) (width : w<2^b) (A : p+w ≤ d) (B : c+w ≤ d) :
    ∃ t, Exec (prices side) s (11*w+1) t ∧ t.reg 76=word b (d+2*w) ∧
      Parser.Frame s t d (2*w) ∧ PairSet side s t p c w d := by
  induction w generalizing p c d s with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨s,.stop h.width,h.out,fun _ _ => rfl,by simp [PairSet]⟩
  | succ w ih =>
    obtain ⟨v,go,post,frame,data⟩ := single side h (by omega) width
    obtain ⟨t,rest,last,fr,tail⟩ := ih post (by omega) (by omega) (by omega) (by omega)
    have nz : s.reg 82≠word b 0 := by rw [h.width];exact Emit.nz (by omega) width
    rw [show 11*(w+1)+1=1+9+1+(11*w+1) by omega]
    refine ⟨t,.more nz go rest,last.trans (by congr 1;omega),
      fun z hz => (fr z (by omega)).trans (frame z (by omega)),?_⟩
    intro i hi
    cases i with
    | zero =>
      exact ⟨(fr (word b d) (.inl (by rw [word_exact (by omega)];omega))).trans data.1,
        (fr (word b (d+1)) (.inl (by rw [word_exact (by omega)];omega))).trans data.2⟩
    | succ i =>
      rw [show d+2*(i+1)=d+2+2*i by omega,show p+(i+1)=p+1+i by omega,
        show c+(i+1)=c+1+i by omega]
      have eq := tail _ (by omega : i<w)
      rw [frame (word b (p+1+i)) (.inl (by rw [word_exact (by omega)];omega)),
        frame (word b (c+1+i)) (.inl (by rw [word_exact (by omega)];omega))] at eq
      exact eq

end WMI.Search.Gather
