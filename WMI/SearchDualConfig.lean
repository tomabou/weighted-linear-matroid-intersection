import WMI.SearchDualChannel

/-! # Static nine-word header per crossing: no row counts or answers -/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

variable {a' p' q' d' z w m : ℕ} {B : Nested.Dispatch.Panel b}

open WMI.Search.Nested.Dispatch
variable {shield : Reg → Prop} {origin : State b} {load left right : Cmd} {e : ℕ}

structure Twin (b : ℕ) where
  addr : ℕ
  cut : ℕ
  fst : Panel b
  snd : Panel b

def Twin.header (A : Twin b) (d : ℕ) :=
  [d,A.fst.table,A.fst.slots.k,2*A.fst.slots.L,A.fst.lanes,
     A.snd.table,A.snd.slots.k,2*A.snd.slots.L,A.snd.lanes]

def config : List Op :=
  [.mov 72 34,.mov 73 24,.lit 79 1,.mov 85 92,.load 74 85,
   .alu .add 85 85 79,.load 56 85,.alu .add 85 85 79,.load 57 85,
   .alu .add 85 85 79,.load 58 85,.alu .add 85 85 79,.load 59 85,
   .alu .add 85 85 79,.load 60 85,.alu .add 85 85 79,.load 61 85,
   .alu .add 85 85 79,.load 62 85,.alu .add 85 85 79,.load 63 85]

variable {A : Twin b}

theorem config_regs (s : State b) (r : Reg) (hr : 87 ≤ r.val) :
    (execute config s).reg r=s.reg r := by
  have ne (j : Reg) (le : j.val < 87) : r ≠ j := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [config,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

theorem configured (tape : Tape s p A.addr ys)
    (table : Lanes.Written s A.addr (A.header d)) :
    let t := execute config s
    t.reg 72=word b p ∧ t.reg 73=word b ys.length ∧ t.reg 74=word b d ∧
      Cache false t A.fst.slots A.fst.table A.fst.lanes ∧
      Cache true t A.snd.slots A.snd.table A.snd.lanes := by
  intro t
  have get (r : Reg) (y : ℕ) (hr : (s.reg r).val = y) : s.reg r=word b y := by
    rw [←hr]
    exact Fin.ext (word_exact (s.reg r).isLt).symm
  let off := fun (n : ℕ) => (Nat.rec (motive:=fun _ => Word b) (s.reg 92)
      (fun _ u => Bin.eval .add u (word b 1)) n)
  have loc (n : ℕ) : off n=word b (A.addr+n) := by
    induction n with
    | zero => exact tape.descriptor
    | succ n ih =>
      change Bin.eval .add (off n) (word b 1)=_
      rw [ih,Parser.add,Nat.add_assoc]
  refine ⟨tape.source,get _ _ tape.length,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · change s.mem (s.reg 92)=_
    rw [tape.descriptor];exact table.1
  · change s.mem (off 1)=_
    rw [loc];exact table.2.1
  · change s.mem (off 2)=_
    rw [loc];exact table.2.2.1
  · change s.mem (off 3)=_
    rw [loc];exact table.2.2.2.1
  · change s.mem (off 4)=_
    rw [loc];exact table.2.2.2.2.1
  · change s.mem (off 5)=_
    rw [loc];exact table.2.2.2.2.2.1
  · change s.mem (off 6)=_
    rw [loc];exact table.2.2.2.2.2.2.1
  · change s.mem (off 7)=_
    rw [loc];exact table.2.2.2.2.2.2.2.1
  · change s.mem (off 8)=_
    rw [loc];exact table.2.2.2.2.2.2.2.2.1

end WMI.Search.Dual
