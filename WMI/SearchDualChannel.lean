import WMI.SearchDualLoop

/-! # One oriented physical loader/filter slot, isolated from the other side -/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

variable {a' p' q' d' z w m : ℕ} {B : Nested.Dispatch.Panel b}

open WMI.Search.Nested.Dispatch
variable {shield : Reg → Prop} {origin : State b} {load left right : Cmd} {e : ℕ}

theorem filter_keeps (run : Exec Cross.Filter.command s n t) (j : Reg)
    (hj : 18 ≤ j.val ∧ j.val ≤ 39) : t.reg j=s.reg j := by
  have ne (v : Reg) (le : v.val < 18 ∨ 39 < v.val) : j ≠ v := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [Cross.Filter.command,Cross.Filter.filter,Cross.Filter.setup,Cross.Filter.batch,
    Cross.Filter.body,Cross.Filter.begin,Cross.Filter.test,Cross.Filter.lane,Cross.Filter.finish,
    Cross.code,remember,Mask.rectangle,Mask.stripe,Mask.code,Mask.body,prepare,allRows,
    row,Cross.setup,Cross.walk,across,Cross.start,Lanes.enumerate,Lanes.extract,Lanes.setup,
    Lanes.bisect,Lanes.emit,Cross.finish,Cross.step,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

structure Tape (s : State b) (p q : ℕ) (ys : List Packet) : Prop where
  source : s.reg 34=word b p
  descriptor : s.reg 92=word b q
  length : (s.reg 24).val=ys.length
  count : (s.reg 28).val=(Mask.queries ys).length
  data : Lanes.Written s p (words request ys)
  paired : Paired ys

def Load (load : Cmd) (shield : Reg → Prop) (origin : State b) (h : ℕ)
    (B : Panel b) (p q a d : ℕ) (f : Frozen) (i : Bool) (ys : List Packet) :=
  ∀ u : State b, Zone shield h a origin u → Tape u p q ys →
    ∃ v j, Exec load u j v ∧ j ≤ B.loadCost ys.length (inputs i ys).length ∧
      Kept u v ∧ Zone shield a d u v ∧ Image B v d f i ys ∧
      v.reg 24=u.reg 24 ∧ v.reg 28=u.reg 28 ∧ v.reg 34=u.reg 34 ∧ v.reg 92=u.reg 92

def channel (load : Cmd) := Cmd.seq load Cross.Filter.command
def time (B : Panel b) (i : Bool) (ys : List Packet) :=
   B.loadCost ys.length (inputs i ys).length + filterFee B i ys

def mergeTime (B : Panel b) (i : Bool) (ys : List Packet) :=
  7*((inputs i ys).length*B.slots.k)+15*(B.slots.k*b)

theorem one (loader : Load load shield origin h B p q a d f i ys)
    (base : a ≤ B.mask) (sep : p+2*ys.length ≤ a)
    (ctrl : Zone shield h a origin s) (tape : Tape s p q ys) :
    ∃ t n rs, Exec (channel load) s n t ∧ n ≤ time B i ys ∧
      Kept s t ∧ Zone shield a d s t ∧ Tape t p q ys ∧
      Deck B.slots t B.table B.lanes d rs ∧ Ready f i B.slots [] ys rs ∧
      Splice.fee rs ≤ mergeTime B i ys ∧ bits rs ≤ B.slots.k*b := by
  obtain ⟨u,j,go,le,keep,fr,im,h24,h28,h34,h92⟩ := loader _ ctrl tape
  obtain ⟨t,k,rs,filterRun,hk,deck,ok,len,bitsLe,post,regs⟩ := matrix im
  have all : Zone shield a d s t :=
    ⟨fun z hz => (post z (by omega)).trans (fr.mem _ hz),
      fun r hr pass => (regs r (by omega)).trans (fr.keep _ hr pass)⟩
  have room := im.room
  have fit := im.fit
  have bound := im.inputs.separate
  refine ⟨_,_,rs,.seq go filterRun,?_,fun r hr lim =>
    (regs r (by omega)).trans (keep _ hr lim),all,?_,deck,ok,?_,bitsLe⟩
  · unfold time;omega
  · exact ⟨(filter_keeps filterRun _ (by decide)).trans (h34.trans tape.source),
      (regs _ (by decide)).trans (h92.trans tape.descriptor),
      by rw [filter_keeps filterRun _ (by decide),h24,tape.length],
      by rw [filter_keeps filterRun _ (by decide),h28,tape.count],
      all.old tape.data (by rw [words_length];exact sep) (by omega),tape.paired⟩
  · rw [Splice.fee,mergeTime,len];omega

end WMI.Search.Dual
