import WMI.SearchEmitMemory

/-! # Entering a live seed or asking for a child, and returning from the callback -/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM
variable {b p z d k room : ℕ} {f : Frozen} {v : Node} {m : Marks} {s t : State b}
variable {ss : List Seed} {vs : Seen} {es : List Event} {E : Engine b f}

theorem nz {i : ℕ} (h : 0 < i) (hi : i < 2^b) : word b i ≠ word b 0 := by
  intro he
  have := congrArg Fin.val he
  rw [word_exact hi,word_val,Nat.zero_mod] at this
  omega

theorem Ready.root {a : Seed} {g : ℕ} (h : Ready E s p z d (a::ss) [] es m k)
    (root : forget a.2 = .source false g) (high : d+2*(es.length+1) < 2^b) :
    ∃ t, Exec request s 13 t ∧ Ready E t (p+3) z d ss [] (es++[.marker a.1]) m k ∧
      Keep E s t ∧ Port t (.root g) ∧ t.reg 18 = s.reg 18 := by
  have data := h.data
  have r := h.reg
  have lo := data.low;have mid := data.mid;have cap := data.cap;have hh := data.high
  rw [List.length_cons] at mid
  obtain ⟨⟨j,hj,idx,lab,_⟩,tail⟩ := data.seeds
  obtain rfl := (Node.source.inj (hj.symm.trans root)).2
  let u := execute seed s
  have keep : Keep E s u := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro i hi
    apply PivotCache.Move.Preserves.value (block_exec seed s)
    simp only [seed,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact later i hi _ (by decide)
  have loaded : u.reg 24 = word b a.1 := by
    change s.mem (s.reg 10) = _
    rw [r.ptr,←idx,word_round]
  have gy : u.reg 22 = word b j := by
    change s.mem (Bin.eval .add (s.reg 10) (s.reg 16)) = _
    rw [r.ptr,r.one,Parser.add,←lab,word_round]
  have next : Ready E u (p+3) z d ss [] es m k := by
    have fields := data.upper (t:=u) (fun _ _ => rfl)
    refine ⟨⟨fields.seeds.2,fields.stack,fields.out,by omega,by omega,cap,hh⟩,
      ⟨?_,?_,r.cursor,r.depth,r.dst,r.count,r.one,r.two⟩,h.hold⟩
    · change Bin.eval .add (Bin.eval .add (s.reg 10) (s.reg 16)) (s.reg 17) = _
      rw [r.ptr,r.one,r.two,Parser.add,Parser.add]
    · change Bin.eval .sub (s.reg 11) (s.reg 16) = _
      rw [r.roots,r.one,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  obtain ⟨done,stable⟩ := next.saveEvent (e:=.marker a.1) high rfl loaded
  exact ⟨_,.no r.depth (.seq (block_exec _ _) (block_exec _ _)),done,keep.join stable,⟨rfl,gy⟩,rfl⟩

theorem Ready.nonempty (h : Ready E s p z d ss (v::vs) es m k) :
    s.reg 13 ≠ word b 0 := by
  have := h.data.cap;have := h.data.high
  rw [h.reg.depth]
  exact nz (by simp) (by omega)

theorem Ready.peek (h : Ready E s p z d ss (v::vs) es m k) :
    ∃ t, Exec request s 6 t ∧ Ready E t p z d ss (v::vs) es m k ∧
      Keep E s t ∧ Port t (.top v) ∧ t.reg 18 = s.reg 18 := by
  let t := execute Emit.peek s
  have keep : Keep E s t := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro i hi
    apply PivotCache.Move.Preserves.value (block_exec Emit.peek s)
    simp only [Emit.peek,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact later i hi _ (by decide)
  have cap := h.data.cap;have high := h.data.high
  rw [List.length_cons] at cap
  have st := h.data.stack
  rw [List.reverse_cons,List.map_append,List.map_singleton] at st
  have recd := (Tape.split st).2
  rw [List.length_map,List.length_reverse,Parser.Tape,role,payload] at recd
  have r := h.reg
  have rt : Regs t p z d ss (v::vs) es :=
    ⟨r.ptr,r.roots,r.cursor,r.depth,r.dst,r.count,r.one,r.two⟩
  refine ⟨t,.yes h.nonempty (block_exec _ _),⟨h.data.upper (fun _ _ => rfl),rt,h.hold⟩,
    keep,⟨?_,?_⟩,rfl⟩
  · change s.mem (Bin.eval .sub (s.reg 12) (s.reg 17)) = _
    rw [r.cursor,r.two,List.length_cons,Parser.sub (by omega) (by omega),
      show z+2*(vs.length+1)-2=z+2*vs.length by omega,recd.1]
  · change s.mem (Bin.eval .sub (s.reg 12) (s.reg 16)) = _
    rw [r.cursor,r.one,List.length_cons,Parser.sub (by omega) (by omega),
      show z+2*(vs.length+1)-1=z+2*vs.length+1 by omega,recd.2.1]

theorem Ready.call {q : Probe} (g : Ready E s p z d ss vs es m k) (port : Port s q)
    (safe : Safe E.ok q) (access : Access f m q) :
    let c := lookup f m q
    ∃ t clocks k', Exec E.code s clocks t ∧ clocks+k' ≤ k+E.fees.unit+E.fees.extra c ∧
      Ready E t p z d ss vs es (after f m c) k' ∧ Protected E s t ∧
      Reply f t c ∧ Port t q ∧ t.reg 18 = s.reg 18 := by
  obtain ⟨t,n,k',he,charge,hold,rep,regs,fr⟩ := E.execute s m k q g.hold safe access port
  refine ⟨_,_,_,he,charge,⟨g.data.upper (fun j hj => fr j (.inr hj)),g.reg.match_ regs,hold⟩,
    ⟨fun i hi => regs i (.inr hi),fun j hj => fr j (.inl hj)⟩,rep,?_,regs 18 (by unfold Pinned;decide)⟩
  cases q <;> simp only [Port,regs 21 (by unfold Pinned;decide),regs 22 (by unfold Pinned;decide)]
    <;> exact port

theorem Ready.miss {v : Node} (h : Ready E s p z d ss (v::vs) es m k)
    (port : Port s (.top v)) (no : Reply f s none) (hi : d+2*(es.length+1)<2^b) :
    ∃ t, Exec reply s 13 t ∧ Ready E t p z d ss vs (es++[.ret v]) m k ∧
      Keep E s t ∧ t.reg 18 = s.reg 18 := by
  obtain ⟨a,c,x,y⟩ := h.popNode port
  obtain ⟨done,kept⟩ := a.saveEvent hi x y
  exact ⟨_,.no no (.yes h.nonempty (.seq (block_exec _ _) (block_exec _ _))),done,c.join kept,rfl⟩

end WMI.Search.Emit

