import WMI.SearchStripeBroadcast

/-!
# Setting up one orientation's price and mask directory

The setup seed is a fixed-length vector of addresses and dimensions.
The number of actual stripe words is not supplied; the same step that
emits the packets computes this count for the numerical consumer.
-/
namespace WMI.Search.Stripe
open WMI.RAM WMI.GX.Bits WMI.Search.Splice
variable {b a p n l k q i j r d w g h : ℕ} {s t u : State b} {side : Bool}
open WMI.Search.Nested.Dispatch
variable {M : Gather.Meta} {B : Panel b} {addr : ℕ}

def inputs : List Reg :=
  [93,94,95,108,96,104,103,122,123,124,125,126,127,128,129,130,131,132,133]
def outputs : List Reg :=
  [122,123,124,125,126,109,127,128,129,130,131,132,133]

def seed (M : Gather.Meta) (B : Panel b) (a p q h n : ℕ) :=
  [a,p,q,h,B.table,B.slots.L,n,M.line,M.remap,M.spill,M.sources,M.targets,
    B.planes,B.flags,B.mask,2^B.shift,B.lanes,B.fields,B.stride]

def read (side : Bool) := Gather.readers side 13 inputs
def init (side : Bool) : List Op :=
  [.lit 99 1,.lit 100 (kind side),.lit 109 0,.mov 97 126,.alu .add 98 127 99,
   .lit 134 (Gather.beginAt side),.alu .add 134 92 134]
def store := Trials.store 134 99 outputs
def emit (side : Bool) := Cmd.seq (block (read side))
  (.seq (block (init side)) (.seq code (block store)))

structure Payload (s : State b) (M : Gather.Meta) (B : Panel b) (d : ℕ) : Prop where
  dest : s.reg 134=word b d
  fields : Trials.Values s [122,123,124,125,126,127,128,129,130,131,132,133]
    [M.line,M.remap,M.spill,M.sources,M.targets,B.planes,B.flags,B.mask,
      2^B.shift,B.lanes,B.fields,B.stride]

theorem map_raw (ctrl : s.reg 92=word b addr)
    (value : Trials.Values s inputs (seed M B a p q h n)) :
    let t := execute (init side) s
    Bank t side a p q h B.table M.targets B.planes B.slots.L n 0 ∧
    Payload t M B (addr+Gather.beginAt side) ∧ t.mem=s.mem ∧
    ∀ i : Reg, i.val≤92 ∨ 134 < i.val → t.reg i=s.reg i := by
  intro t
  have high : Trials.Values s [122,123,124,125,126,127,128,129,130,131,132,133]
      [M.line,M.remap,M.spill,M.sources,M.targets,B.planes,B.flags,B.mask,
        2^B.shift,B.lanes,B.fields,B.stride] := value.2.2.2.2.2.2.2
  have wide : s.reg 127=word b B.planes := high.2.2.2.2.2.1
  have save (i : Reg) (ok : i.val<97 ∨ 100 < i.val ∧ i.val<109 ∨ 109 < i.val ∧ i.val<134 ∨ 134 < i.val) :
      t.reg i=s.reg i := by
    have ne (j : Reg) (hj : 97≤j.val ∧ j.val≤100 ∨ j=109 ∨ j=134) : i≠j := by
      rintro rfl;rcases hj with h|rfl|rfl <;> omega
    apply PivotCache.Move.Preserves.value (block_exec _ _)
    simp only [init,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact ne _ (by decide)
  refine ⟨⟨(save _ (by decide)).trans value.2.2.2.1,(save _ (by decide)).trans value.1,
    (save _ (by decide)).trans value.2.1,(save _ (by decide)).trans value.2.2.1,
    (save _ (by decide)).trans value.2.2.2.2.1,high.2.2.2.2.1,?_,rfl,rfl,
    (save _ (by decide)).trans value.2.2.2.2.2.2.1,(save _ (by decide)).trans value.2.2.2.2.2.1,rfl⟩,
    ⟨?_,high.shift ?_⟩,rfl,?_⟩
  · change Bin.eval .add (s.reg 127) (word b 1)=_
    rw [wide,Parser.add]
  · change Bin.eval .add (s.reg 92) (word b (Gather.beginAt side))=_
    rw [ctrl,Parser.add]
  · intro i hi
    apply save
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · exact fun i hi => save _ (by omega)

theorem map_seed (pin : s.reg 92=word b addr)
    (src : Lanes.Written s (addr+Gather.beginAt side+13) (seed M B a p q h n)) :
    let v := execute (read side) s
    let t := execute (init side) v
    Bank t side a p q h B.table M.targets B.planes B.slots.L n 0 ∧
    Payload t M B (addr+Gather.beginAt side) ∧ t.mem=s.mem ∧
    ∀ i : Reg, i.val≤92 ∨ 134 < i.val → t.reg i=s.reg i := by
  obtain ⟨value,mem,fr⟩ := Gather.readers_load side (rs:=inputs)
    (by decide) (by decide) rfl pin src
  intro v t
  have ctrl : v.reg 92=word b addr := (fr _ (by decide)).trans pin
  obtain ⟨bank,payload,noop,save⟩ := map_raw (side:=side) ctrl value
  refine ⟨bank,payload,noop.trans mem,?_⟩
  intro i hi
  refine (save i hi).trans (fr _ ?_)
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false,not_or]
  repeat' first | constructor | rintro rfl;revert hi;decide

theorem materialize (data : Payload s M B d) (go : Exec code s k t)
    (count : t.reg 109=word b B.slots.k) (one : t.reg 99=word b 1) (fit : d+13<2^b) :
    let u := execute store t
    Lanes.Written u d (M.header B) ∧ Parser.Frame t u d 13 ∧
      ∀ i : Reg, i≠134 → u.reg i=t.reg i := by
  have values := data.fields.shift (t:=t) (by
    intro i hi;apply saved go
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have payload : Trials.Values t outputs (M.header B) :=
    ⟨values.1,values.2.1,values.2.2.1,values.2.2.2.1,values.2.2.2.2.1,count,values.2.2.2.2.2⟩
  have ptr : t.reg 134=word b d := (saved go _ (by decide)).trans data.dest
  obtain ⟨written,frame,_,keep⟩ := Trials.store_exec payload ptr one (by decide)
    (by decide) fit
  exact ⟨written,frame,keep⟩

end WMI.Search.Stripe
