import WMI.SearchNestedOuter

/-!
# Last row erasure on the RAM

The ordinary splice code with no crossing stripes deletes a row in
constant time. All retained records remain in their parser ABI. This
pass uses r34/r35 as source/destination and r24/r27 for count/status.
-/
namespace WMI.Search.Nested
open Cut Recursive RouteRAM
variable {f : Frozen} {k top : ℕ} {g : DAG} {x : Token} {v : Node} {m : Seen}
variable {p q : Skeleton} {xs : List Token} {ys : List Packet} {caps : Budget}

variable {i : Bool} {a : ℕ} {w : Node}
open Atom

variable {ss : List Seed}

open WMI.RAM WMI.Search.Cross
variable {b p a d l j n : ℕ} {s t y : State b}

def empty (pos : 0 < b) : Splice.Slots b :=
  ⟨0,0,[],fun _ => 0,fun _ => ⟨0,pos⟩,fun _ => .source false 0,
    by simp,by simp,by simp,by simp⟩

def asRoot : Packet → Token
 | .frame e => .keep e
 | .seed v => .plain v
 | .row v => .cross v

theorem zero (pos : 0 < b) (ys : List Packet) :
    Splice.Aligned (empty pos) [] ys ∧
    Splice.assemble (empty pos) [] ys=(erase ys).map asRoot ∧
    Splice.words Splice.tag ((erase ys).map asRoot) = Splice.words Splice.request (erase ys) ∧
    (erase ys).length ≤ ys.length := by
  induction ys with
  | nil => exact ⟨rfl,rfl,rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨ok,e,w,n⟩ := ih
    cases x with
    | frame | seed =>
      refine ⟨ok,congrArg (List.cons _) e,?_,Nat.succ_le_succ n⟩
      unfold Splice.words at *
      simp only [erase,List.map_cons,List.flatMap_cons,w]
      rfl
    | row v =>
      have clean : (empty pos).Clean [] := by simp [Splice.Slots.Clean,Splice.Lane,empty]
      exact ⟨⟨le_rfl,clean,ok⟩,e,w,n.trans (Nat.le_succ _)⟩

def reset : List Op :=
  [.mov 72 34,.mov 73 24,.mov 74 35,.lit 75 0,.lit 76 0,.lit 77 0,.lit 44 0]
def strip := Cmd.seq (block reset) (.seq Splice.code (.op (.mov 24 80)))

theorem splice_ports (run : Exec Splice.code s j t) (i : Reg)
    (out : i.val < 72 ∨ 87 ≤ i.val) : t.reg i=s.reg i := by
  have ne (l : Reg) (hl : 72 ≤ l.val ∧ l.val < 87) : i ≠ l := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [Splice.code,Splice.init,Splice.scan,Splice.next,Splice.ahead,Splice.expand,
    Splice.setup,Splice.stripes,Splice.stripe,Splice.header,Splice.lanes,Splice.emit,
    Splice.loadLane,Splice.push,Splice.bump,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

theorem strip_exec (input : Prepared s p ys)
    (src : s.reg 34=word b p) (dst : s.reg 35=word b d)
    (width : 30 < 2^b) (gap : p+2*ys.length ≤ d) (fit : d+2*ys.length < 2^b) :
    ∃ t k, Exec strip s k t ∧ k ≤ 15*ys.length+12 ∧
      Lanes.Written t d (Splice.words Splice.request (erase ys)) ∧
      (t.reg 24).val=(erase ys).length ∧ t.reg 27=s.reg 27 ∧
      Parser.Frame s t d (2*ys.length) := by
  have pos : 0 < b := by by_contra! h;rw [show b=0 by omega] at width;contradiction
  let C := empty pos
  obtain ⟨ok,e,w,n⟩ := zero pos ys
  let u := execute reset s
  have start : Splice.Args C u 0 p d 0 [] ys := by
    refine ⟨src,?_,dst,rfl,rfl,rfl,rfl,trivial,fun _ hx => False.elim (by cases hx),
      Nat.zero_le _,Nat.zero_le _,Nat.zero_lt_of_lt width,
      Splice.written_same (s:=s) rfl input.1,gap,ok,width⟩
    change s.reg 24=_
    rw [←input.2.1,word_round]
  rw [Splice.aligned ok] at e
  obtain ⟨v,k,go,le,out,l⟩ := Splice.exec start (by rw [e,List.length_map];omega)
  have fr := out.2
  have last := out.1
  rw [e,w] at last
  rw [e,List.length_map] at fr l
  refine ⟨_,_,.seq (block_exec _ _) (.seq go .op),?_,Splice.written_same (s:=v) rfl last,
    l,splice_ports go 27 (.inl (by decide)),fun z hz => fr z (by omega)⟩
  change 7+(k+1) ≤ _
  change k ≤ 15*ys.length+0+4 at le
  omega

theorem conclude {ticks : List Tick}
    (len : (t.reg 24).val=(clip Packet.cost caps (flatten ticks)).length)
    (acc : (t.reg 27).val=(Trim.accepted caps (flatten ticks)).toNat)
    (data : Lanes.Written t d (Splice.words Splice.request (clip Packet.cost caps (flatten ticks)))) :
    Concludes t d (Search.commit caps ticks) := by
  rw [Trim.commit_packets]
  rw [Atom.clip_map] at data len
  by_cases success : Trim.accepted caps (flatten ticks)=true
  · rw [success] at acc
    rw [show ticks.map (Packet.frame ∘ Tick.event)=flatten ticks from rfl,ite_eq_left success]
    exact ⟨acc,by rw [len,flatten,List.length_map,List.length_map],frames _ data⟩
  · rw [Bool.eq_false_iff.mpr success] at acc
    rw [show ticks.map (Packet.frame ∘ Tick.event)=flatten ticks from rfl,ite_eq_right success]
    exact acc

theorem final_tape (h : Ordered f) (ok : Correct f ss)
    (input : Prepared s p (result (full f) (roots ss) caps))
    (flag : (s.reg 27).val=(Trim.accepted caps (result (full f) (roots ss) caps)).toNat)
    (src : s.reg 34=word b p) (dst : s.reg 35=word b d)
    (width : 30 < 2^b) (gap : p+2*(result (full f) (roots ss) caps).length ≤ d)
    (fit : d+2*(result (full f) (roots ss) caps).length < 2^b) :
    let rs := result (full f) (roots ss) caps
    ∃ t k, Exec strip s k t ∧ k ≤ 15*rs.length+12 ∧
      Concludes t d (epoch caps f.dag ss [] []) ∧ Parser.Frame s t d (2*rs.length) := by
  obtain ⟨t,k,go,le,data,len,acc,fr⟩ := strip_exec input src dst width gap fit
  obtain ⟨e,g⟩ := outer h ok caps
  rw [e] at data len
  rw [←erase_accept,e,RouteRAM.accepts] at flag
  rw [←g]
  refine ⟨t,k,go,le,?_,fr⟩
  exact conclude len ((congrArg Fin.val acc).trans flag) data

end WMI.Search.Nested
