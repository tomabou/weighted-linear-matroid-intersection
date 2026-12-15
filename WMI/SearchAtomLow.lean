import WMI.SearchAtomLaunch

/-! # Exact lower discovery on a mixed token tape -/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}

open Cut
variable {f : Frozen} {top : ℕ} {i : Bool} {seed : Seed} {ss : List Seed}


def lowMode (f : Frozen) : Node → Mode
  | .source i _ => .src i
  | .target i g => if f.mate i g ∧ f.rank (.source (!i) g) < f.cut then .pair i else .leaf i

def SilentBelow (f : Frozen) :=
  ∀ i g, f.rank (.source i g) < f.cut → f.dag.lowRow i g = []

def asPackets (x : List Event × Seen) := (x.1.map Packet.frame,x.2)

theorem low_source (h : SilentBelow f) (hi : f.rank (.source i g) < f.cut) :
    asPackets (scan (visit (lowBody f.dag) (.source i g)) m) =
      scan (source false i g) m := by
  rw [visit,lowBody.eq_1,nodes (F:=fun v => Tree.guard v (lowBody f.dag v))]
  have no : f.dag.lowChildren (.source i g) = [] := by
    rw [Graph.lowChildren,h _ _ hi];rfl
  by_cases old : Node.source i g ∈ m <;>
    simp [no,opening,forest,scan,source,asPackets,old]

theorem low_call (h : SilentBelow f) (hi : f.rank v < f.cut) :
    asPackets (scan (visit (lowBody f.dag) v) m) =
      scan (template false (Parser.label v) (lowMode f v)) m := by
  cases v with
  | source i g => exact low_source h hi
  | target i g =>
    rw [visit,lowBody.eq_1,nodes (F:=fun v => Tree.guard v (lowBody f.dag v))]
    have mate : f.dag.lowMate i g =
      (if f.mate i g ∧ f.rank (.source (!i) g) < f.cut then some g else none) := rfl
    by_cases fresh : Node.target i g ∈ m
    · rw [lowMode]
      split <;> simp [scan,fresh,target,template,asPackets,Parser.label]
    by_cases local' : f.mate i g ∧ f.rank (.source (!i) g) < f.cut
    · have ok := low_source (m:=Node.target i g::m) h local'.2
      unfold asPackets visit at ok
      have oe := congrArg Prod.fst ok
      have os := congrArg Prod.snd ok
      simp [scan] at oe os
      simp [asPackets,Graph.lowChildren,opening,lowMode,mate,local',template,target,forest,scan,
        fresh,Parser.label,oe,os]
    · rw [ite_eq_right local'] at mate
      rw [lowMode,ite_eq_right local']
      cases i <;> simp [asPackets,Graph.lowChildren,opening,mate,template,target,forest,scan,
          fresh,Parser.label]

def flatten (ts : List Tick) := ts.map (Packet.frame ∘ Tick.event)

theorem low_token {t : Token} (h : SilentBelow f) (hi : Limited f f.cut t) :
    let z := expand (lowBody f.dag) m t
    (flatten z.1,z.2) = scan (term false (lowMode f) t) m := by
  cases t with
  | keep e => rfl
  | plain v | cross v =>
    simpa only [term,flatten,expand,List.map_map,Function.comp_def,Tick.event,asPackets]
      using low_call (m:=m) h (v:=v) hi

theorem low_result (h : SilentBelow f) (ok : ∀ t ∈ ts, Limited f f.cut t) :
    let z := splice (lowBody f.dag) m ts
    (flatten z.1,z.2) = discover false (lowMode f) ts m := by
  unfold discover
  induction ts generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp ok
    rw [splice,forest,scan.eq_4,←low_token h hx]
    have next := ih (m:=(expand (lowBody f.dag) m x).2) rest
    dsimp only at next ⊢
    rw [←next]
    simp [flatten]


def output (caps : Budget) (f : Frozen) (ts : List Token) :=
  Search.commit caps (clip total caps (lowerPass (lowBody f.dag) [] caps ts))

theorem output_eq (caps : Budget) (f : Frozen) (ts : List Token) :
    output caps f ts = Search.commit caps (splice (lowBody f.dag) [] ts).1 := by
  rw [output,lowerPass_eq,clip_absorb _ _ (by
    intro x; cases x <;> first | exact Or.inl rfl | exact Or.inr rfl)
    _ _ (fun _ => le_rfl),commit_clip]

theorem clip_map (ts : List Tick) (caps : Budget) :
    clip Packet.cost caps (flatten ts)=flatten (clip total caps ts) := by
  induction ts generalizing caps with
  | nil => rfl
  | cons x xs ih =>
    rw [clip_cons,flatten,List.map_cons,clip_cons,
      show ((Packet.frame ∘ Tick.event) x).cost=total x from rfl]
    by_cases h : stop caps (total x)=true
    · rw [ite_eq_left h,ite_eq_left h];rfl
    · rw [ite_eq_right h,ite_eq_right h]
      exact congrArg (List.cons _) (ih _)

theorem frames (ts : List Tick)
    (tape : Lanes.Written s d (words request (flatten ts))) :
    Parser.Tape s d (ts.map Tick.event) := by
  induction ts generalizing d with
  | nil => trivial
  | cons x xs ih => exact ⟨tape.1,tape.2.1,ih (d:=d+2) tape.2.2⟩

def Concludes (t : State b) (d : ℕ) : Option (List Event) → Prop
 | none => (t.reg 27).val=0
 | some es => (t.reg 27).val=1 ∧ (t.reg 24).val=es.length ∧ Parser.Tape t d es

theorem concluded {ticks : List Tick} {caps : Budget}
    (done : Trim.Done s t d (clip Packet.cost caps (flatten ticks))
      (Trim.accepted caps (flatten ticks))) :
    Concludes t d (Search.commit caps ticks) := by
  rw [Trim.commit_packets]
  rw [clip_map] at done
  by_cases success : Trim.accepted caps (flatten ticks)=true
  · rw [success] at done
    rw [show ticks.map (Packet.frame ∘ Tick.event)=flatten ticks from rfl,ite_eq_left success]
    exact ⟨done.accept,by rw [done.count,flatten,List.length_map,List.length_map],
      frames _ done.tape⟩
  · rw [Bool.eq_false_iff.mpr success] at done
    rw [show ticks.map (Packet.frame ∘ Tick.event)=flatten ticks from rfl,ite_eq_right success]
    exact done.accept

theorem preserve_tree (sk : Skeleton) (j : Reg) (lo : 12 ≤ j.val) :
    PivotCache.Move.Preserves (compileTree sk) j := by
  have ne (i : Reg) (low : i.val < 12) : j ≠ i := by rintro rfl;omega
  induction sk <;> simp only [compileTree,guard,emit,test,block,PivotCache.Move.Preserves]
  all_goals repeat' first | assumption | constructor | exact ne _ (by decide)

theorem preserve_dispatch (rows : Bool) (n : ℕ) (j : Reg) (lo : 12 ≤ j.val) :
    PivotCache.Move.Preserves (dispatch rows n) j := by
  have ne (i : Reg) (low : i.val < 12) : j ≠ i := by rintro rfl;omega
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [dispatch]
    refine ⟨?_,preserve_tree _ _ lo,ih⟩
    simp only [compare,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact ne _ (by decide)

theorem preserve_code {k : ℕ} (run : Exec (code rows) s k t) (j : Reg) (lo : 12 ≤ j.val) :
    t.reg j=s.reg j := by
  have ne (i : Reg) (low : i.val < 12) : j ≠ i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [code,loop,body,split,read,select,emit,block,PivotCache.Move.Preserves]
  repeat' first | exact preserve_dispatch _ _ _ lo | constructor | exact ne _ (by decide)

def finish := Cmd.seq (.op (.mov 20 2))
  (.seq (code false) (.seq (.op (.mov 21 3)) Trim.code))

variable {caps : Budget}

theorem finish_exec (h : SilentBelow f) (ok : ∀ t ∈ ts, Limited f f.cut t)
    (input : Args J s p d (lowMode f) ts []) (limit : BudgetInput s caps) :
    ∃ t k, Exec finish s k t ∧ k ≤ 214*ts.length+11 ∧
      Concludes t d (output caps f ts) ∧
      (∀ z : Word b, z.val < J.z → t.mem z = s.mem z) := by
  let u := (Op.mov 20 2).exec s
  have gap := input.gap
  have fit := input.fit
  have data : Input J u p d (lowMode f) ts :=
    ⟨written_same (s:=s) rfl input.stream,
      fun x hx => (input.headers x hx).frame input.base (by omega) (fun _ _ => rfl),
      input.base,input.fits,gap,fit⟩
  have start : Args J u p d (lowMode f) ts [] :=
    ⟨data,input.cursor,input.left,input.dest,input.db,input.marks,input.data,
      input.widthOK,input.room⟩
  obtain ⟨v,j,go,price,out,cnt,_⟩ := exec start false
  have size := bound false (lowMode f) ts []
  have room := input.room
  let y := (Op.mov 21 3).exec v
  have trim : Trim.Args y d caps (discover false (lowMode f) ts []).1 := by
    refine ⟨?_,?_,?_,?_,by have := input.widthOK;omega,limit.width,
      written_same (s:=v) rfl out.1,by omega⟩
    · exact (preserve_code go 20 (by decide)).trans input.dest
    · change v.reg 3 = _
      rw [←cnt,word_round]
    · exact (preserve_code go 22 (by decide)).trans limit.left
    · exact (preserve_code go 23 (by decide)).trans limit.right
  obtain ⟨t,k,ex,cost,done⟩ := Trim.exec trim
  have sz := (Recursive.clip_sublist Packet.cost caps
    (discover false (lowMode f) ts []).1).length_le
  refine ⟨t,_,.seq .op (.seq go (.seq .op ex)),by omega,?_,?_⟩
  · rw [output_eq]
    rw [← low_result h ok] at done
    exact concluded done
  · intro z hz
    exact (congrFun done.mem z).trans (out.prior gap z hz)

end WMI.Search.Atom
