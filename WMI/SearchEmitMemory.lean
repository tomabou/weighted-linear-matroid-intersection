import WMI.SearchEmitBase

namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM
variable {b p z d k room : ℕ} {f : Frozen} {v : Node} {m : Marks} {s t : State b}
variable {ss : List Seed} {vs : Seen} {es : List Event} {E : Engine b f}

theorem Seeds.lower (x : SeedRAM.Tape s p ss) (hi : p+3*ss.length ≤ z)
    (space : z < 2^b) (fr : ∀ i : Word b, i.val < z → t.mem i=s.mem i) :
    SeedRAM.Tape t p ss := by
  induction ss generalizing p with
  | nil => trivial
  | cons a ss ih =>
    rw [List.length_cons] at hi
    obtain ⟨⟨g,root,idx,lab,side⟩,tail⟩ := x
    refine ⟨⟨g,root,?_,?_,?_⟩,ih tail (by omega)⟩
    all_goals rwa [fr _ (by rw [word_exact (by omega)];omega)]

theorem Ready.saveEvent {e : Event} (h : Ready E s p z d ss vs es m k)
    (hi : d+2*(es.length+1)<2^b) (op : s.reg 23 = word b (Parser.kind e))
    (arg : s.reg 24 = word b (Parser.payload e)) :
    let t := execute save s
    Ready E t p z d ss vs (es++[e]) m k ∧ Keep E s t := by
  intro t
  have g := h.reg
  have data := h.data
  have hl := data.low;have hm := data.mid;have hc := data.cap
  have mem : t.mem = ((s.write (word b (d+2*es.length)) (word b (Parser.kind e))).write
      (word b (d+2*es.length+1)) (word b (Parser.payload e))).mem := by
    change ((s.write (s.reg 14) (s.reg 23)).write
      (Bin.eval .add (s.reg 14) (s.reg 16)) (s.reg 24)).mem = _
    rw [g.dst,g.one,op,arg,Parser.add]
  obtain ⟨a,c,fr⟩ := stored mem (by omega)
  have stable := data.lower (t:=t) (fun j hj => fr _ (.inl hj))
  have keep : Keep E s t := by
    refine ⟨?_,fun j hj => fr _ (.inl (by omega))⟩
    intro j hj
    apply PivotCache.Move.Preserves.value (block_exec save s)
    simp only [save,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact later j hj _ (by decide)
  refine ⟨⟨⟨stable.seeds,stable.stack,Tape.append stable.out ⟨a,c,trivial⟩,hl,hm,hc,?_⟩,
    ⟨g.ptr,g.roots,g.cursor,g.depth,?_,?_,g.one,g.two⟩,E.stable keep.2 h.hold⟩,keep⟩
  · simpa using hi
  · change Bin.eval .add (Bin.eval .add (s.reg 14) (s.reg 16)) (s.reg 16) = _
    rw [g.dst,g.one,Parser.add,Parser.add,List.length_append,List.length_singleton]
    congr 1
  · change Bin.eval .add (s.reg 15) (s.reg 16) = _
    rw [g.count,g.one,Parser.add,List.length_append,List.length_singleton]

theorem role (v : Node) : Parser.kind (openTag v) = knd v := by cases v <;> rfl
theorem payload (v : Node) : Parser.payload (openTag v) = Parser.label v := by cases v <;> rfl

theorem Ready.pushNode (h : Ready E s p z d ss vs es m k)
    (hi : z+2*(vs.length+1) ≤ d) (rep : Reply f s (some v)) :
    let t := execute push s
    Ready E t p z d ss (v::vs) es m k ∧ Keep E s t ∧
    t.reg 23 = word b (Parser.kind (openTag v)) ∧
    t.reg 24 = word b (Parser.payload (openTag v)) := by
  intro t
  have g := h.reg
  have data := h.data
  have hl := data.low;have hm := data.mid;have hh := data.high
  have mem : t.mem = ((s.write (word b (z+2*vs.length)) (word b (knd v))).write
      (word b (z+2*vs.length+1)) (word b (Parser.label v))).mem := by
    change ((s.write (s.reg 12) (s.reg 27)).write
      (Bin.eval .add (s.reg 12) (s.reg 16)) (s.reg 28)).mem = _
    rw [g.cursor,g.one,rep.1,rep.2.1,Parser.add]
  obtain ⟨a,c,fr⟩ := stored mem (by omega)
  have stable := Seeds.lower data.seeds hm (t:=t) (by omega) (fun j hj => fr _ (.inl (by omega)))
  have out := Tape.upper data.out (t:=t) le_rfl hh (fun j hj => fr _ (.inr (by omega)))
  have keep : Keep E s t := by
    refine ⟨?_,fun j hj => fr _ (.inl (by omega))⟩
    intro j hj
    apply PivotCache.Move.Preserves.value (block_exec push s)
    simp only [push,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact later j hj _ (by decide)
  have stack := data.stack.frame (t:=t) (fun j hj => fr _ (.inl hj))
    (by rw [List.length_map,List.length_reverse]) (by omega)
  rw [role,payload]
  refine ⟨⟨⟨stable,?_,out,hl,hm,hi,hh⟩,
    ⟨g.ptr,g.roots,?_,?_,g.dst,g.count,g.one,g.two⟩,E.stable keep.2 h.hold⟩,keep,rep.1,rep.2.1⟩
  · rw [List.reverse_cons,List.map_append,List.map_singleton]
    apply Tape.append stack
    rw [List.length_map,List.length_reverse]
    rw [Parser.Tape,role,payload]
    exact ⟨a,c,trivial⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 12) (s.reg 16)) (s.reg 16) = _
    rw [g.cursor,g.one,Parser.add,Parser.add,List.length_cons]
    congr 1
  · change Bin.eval .add (s.reg 13) (s.reg 16) = _
    rw [g.depth,g.one,Parser.add,List.length_cons]

theorem Tape.split {xs ys : List Event} (h : Parser.Tape s z (xs++ys)) :
    Parser.Tape s z xs ∧ Parser.Tape s (z+2*xs.length) ys := by
  induction xs generalizing z with
  | nil => exact ⟨trivial,h⟩
  | cons e xs ih =>
    rw [List.length_cons,show z+2*(xs.length+1)=z+2+2*xs.length by omega]
    obtain ⟨h₁,h₂⟩ := ih h.2.2
    exact ⟨⟨h.1,h.2.1,h₁⟩,h₂⟩

theorem Ready.popNode (h : Ready E s p z d ss (v::vs) es m k)
    (port : Port s (.top v)) :
    let t := execute drop s
    Ready E t p z d ss vs es m k ∧ Keep E s t ∧
    t.reg 23 = word b (Parser.kind (.ret v)) ∧
    t.reg 24 = word b (Parser.payload (.ret v)) := by
  intro t
  have g := h.reg
  have data := h.data
  have hc := data.cap;have hh := data.high
  rw [List.length_cons] at hc
  have data := data.upper (t:=t) (fun _ _ => rfl)
  have stack := data.stack
  rw [List.reverse_cons,List.map_append] at stack
  have keep : Keep E s t := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro j hj
    apply PivotCache.Move.Preserves.value (block_exec drop s)
    simp only [drop,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact later j hj _ (by decide)
  refine ⟨⟨⟨data.seeds,(Tape.split stack).1,data.out,data.low,data.mid,by omega,hh⟩,
    ⟨g.ptr,g.roots,?_,?_,g.dst,g.count,g.one,g.two⟩,h.hold⟩,keep,?_,port.2⟩
  · change Bin.eval .sub (s.reg 12) (s.reg 17) = _
    rw [g.cursor,g.two,List.length_cons,Parser.sub (by omega) (by omega)]
    congr 1
  · change Bin.eval .sub (s.reg 13) (s.reg 16) = _
    rw [g.depth,g.one,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  · change Bin.eval .add (s.reg 21) (word b 4) = _
    rw [port.1,Parser.add]
    rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;> rfl

end WMI.Search.Emit

