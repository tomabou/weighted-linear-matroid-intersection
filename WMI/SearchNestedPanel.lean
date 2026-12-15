import WMI.SearchNestedStages

/-! # Packed crossing invoked on the actual chronological parent result -/
namespace WMI.Search.Nested.Dispatch
open WMI.RAM WMI.Search.Cut WMI.Search.Splice WMI.Search.Cross WMI.Search.RouteRAM
variable {f : Frozen} {top : ℕ} {xs : List Token} {ys zs : List Packet} {caps : Budget}
variable {b i j k l p q d a e c h n m pc : ℕ} {s t u : State b} {load : Cmd}

variable {shield : Reg → Prop} {x : Line} {ls rs : List Line} {P Q : State b → Prop}

variable {w y z : ℕ} {origin : State b}

structure Panel (b : ℕ) where
  index : ℕ
  kind : ℕ
  slots : Splice.Slots b
  mask : ℕ
  lanes : ℕ
  table : ℕ
  shift : ℕ
  fields : ℕ
  stride : ℕ
  flags : ℕ
  planes : ℕ
  loadCost : ℕ → ℕ → ℕ

variable {B : Panel b}

def Panel.line (B : Panel b) (p d : ℕ) : Line := ⟨.cross,p,B.index,B.kind,d⟩

def Panel.fee (B : Panel b) (ys : List Packet) :=
  let n := (Mask.queries ys).length
  B.loadCost ys.length n + Splice.cost b B.shift n B.slots.k B.planes ys.length + 27

structure Filled (B : Panel b) (s : State b) (p d : ℕ)
    (ys : List Packet) (support : Support) : Prop where
  work : Work B.slots s B.mask B.lanes B.table p d ys
  inputs : Cross.Filter.Inputs s B.mask (Mask.queries ys).length B.slots.k
    B.lanes B.shift B.fields B.flags B.stride B.planes
  holes : Padding B.slots s (Mask.queries ys).length B.flags B.planes
  cells : ∀ x ∈ B.slots.cols, ∀ j, ∀ hj : j < (Mask.queries ys).length,
    WMI.GX.Bits.bit (Cross.Filter.available s B.fields B.flags B.stride B.planes
      (B.slots.chunk x*(Mask.queries ys).length+j)) (B.slots.lane x) =
      support (Mask.queries ys)[j] x

/-- The number of queries comes from the upper child, never from the
instruction record. The loader may read the immutable prefix and its
own panel storage but must preserve the unprocessed schedule. -/
def Loader (load : Cmd) (shield : Reg → Prop) (origin : State b) (base : ℕ)
    (B : Panel b) (p a d e : ℕ) (ys : List Packet) (support : Support) :=
  ∀ u : State b, Zone shield base a origin u →
    u.reg 34=word b p → u.reg 2=word b B.index → u.reg 3=word b B.kind →
    u.reg 4=word b d → Atom.Prepared u p ys →
    ∃ v j, Exec load u j v ∧ j ≤ B.loadCost ys.length (Mask.queries ys).length ∧
      Kept u v ∧ Zone shield a e u v ∧ Filled B v p d ys support

theorem panel (ctrl : Zone shield h a origin s)
    (input : Atom.Prepared s p ys)
    (order : B.slots.cols=f.dag.columns) (text : Splice.command.span < 2^b)
    (start : a ≤ B.mask) (space : d+2*(ys.length+B.slots.k*b) ≤ e)
    (loader : Loader load shield origin h B p a d e ys f.dag.support) :
    Proc (.seq load Splice.command) shield caps a e [B.line p d] (B.fee ys) s
      (Tokens d (firstRows f.dag.columns f.dag.support [] ys)) := by
  apply singleton
  intro pc n _ dec
  let u := (Op.mov 34 0).exec (execute fetch s)
  have keep (i : Reg) (hi : 87 ≤ i.val) : u.reg i=(execute fetch s).reg i := by
    have ne : i ≠ 34 := by rintro rfl;revert hi;decide
    exact State.put_ne _ _ ne
  have pre : Zone shield h a origin u :=
    ⟨ctrl.mem,fun i hi pass =>
      ((keep i (by omega)).trans (fetch_kept _ i hi)).trans (ctrl.keep _ hi pass)⟩
  obtain ⟨v,j,go,le,kept,fr,ready⟩ := loader u pre dec.input dec.arg dec.parm dec.dest
    ⟨written_same (s:=s) rfl input.1,input.2⟩
  obtain ⟨t,k,ex,fee,frame,bd,len,tape⟩ := Splice.carry ready.work text ready.inputs ready.holes
    f.dag.support ready.cells
  let r := (Op.mov 24 80).exec t
  have post (i : Reg) (hi : 87 ≤ i.val) : r.reg i=v.reg i := by
    have ne : i ≠ 24 := by rintro rfl;revert hi;decide
    exact (State.put_ne _ _ ne).trans (across_ports ex i hi)
  rw [order] at len tape
  refine ⟨r,_,.seq .op (.seq (.seq go ex) .op),?_,?_,⟨?_,?_⟩,written_same (s:=t) rfl tape,len⟩
  · simp only [Panel.fee]
    omega
  · exact fun i hi lim => ((post i hi).trans (kept i hi lim)).trans (keep i hi)
  · intro z hz
    have lo := ready.work.room
    exact (frame z (by omega)).trans (fr.mem z hz)
  · intro i hi pass
    exact ((post i (by omega)).trans (fr.keep i hi pass)).trans
      ((keep i (by omega)).trans (fetch_kept _ i hi))

end WMI.Search.Nested.Dispatch
