import WMI.SearchStackLaunch

/-!
# Actual accepted search events through to physical pivot arguments

No path, terminal, alternating pattern or cursor-transition witness
is provided to the machine. The inverse labels and event records below
are the interface with the frozen search, not additional advice.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut WMI.Search.Parser WMI.RAM Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {s : c.At} {p : Priority E r} {x y : Labels E r}
variable {k i j : Fin r} {a : E} {vs : List (V E r)} {ins outs : List E}
variable {Δ : ℕ} (q : Sheet p s x y Δ F₀ F₁)
variable [DecidableEq E]

def Sheet.serves (path : Seen) : Prop :=
  let ms := p.projectLeft q.v₀ q.fs₀ path
  let ns := p.projectRight q.v₁ q.fs₁ path
  path.length = 4*ms.length ∧
  ∀ {b : ℕ} (v : State b) (u : ℕ), Line v u path →
    Parser.Tags v (p.tag ∘ q.v₀.basic) (p.tag ∘ q.v₁.basic)
      (p.tag ∘ q.v₀.free) (p.tag ∘ q.v₁.free) u ms ns

theorem Chunk.serve (ch : Chunk s x y i j a)
    (tail : q.serves (vs.map (p.node s))) :
    let path := (four s i j a vs).map (p.node s)
    q.serves path ∧
    ∃ m ms n ns, p.projectLeft q.v₀ q.fs₀ path = m::ms ∧
      p.projectRight q.v₁ q.fs₁ path = n::ns ∧ m.g = i := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address q.grid.left q.grid.right
  obtain ⟨hl,hr⟩ := ch.heads (p:=p) (vs:=vs) q.grid.left q.grid.right q.hc₀ q.hc₁ hu hv
  refine ⟨?_,_,_,_,_,hl,hr,rfl⟩
  dsimp only [Sheet.serves]
  rw [hl,hr]
  obtain ⟨len,line⟩ := tail
  constructor
  · simp only [four,List.map_cons,List.length_cons,len]
    omega
  · intro b w z h
    have he : p.node s (false,.inl a) = .target false (p.tag (.inl a)) := by simp [node,ch.free]
    have hh : p.node s (true,.inl a) = .source true (p.tag (.inl a)) := by simp [node,ch.free]
    simp only [four,List.map_cons,basic_left,basic_right,he,hh,Line,label] at h
    refine ⟨?_,line _ _ h.2.2.2.2⟩
    simp only [Function.comp_apply,q.grid.left,q.grid.right,hu,hv]
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem Segments.serve (seq : Segments s x y k i vs ins outs) :
    let path := ((false,s.b₀ i)::vs).map (p.node s)
    q.serves path ∧
    ∃ m ms n ns, p.projectLeft q.v₀ q.fs₀ path = m::ms ∧
      p.projectRight q.v₁ q.fs₁ path = n::ns ∧ m.g = i := by
  induction seq with
  | done ch _ => exact ch.serve q (vs:=[]) ⟨rfl,fun _ _ _ => trivial⟩
  | more ch _ _ _ ih => exact ch.serve q ih.1


namespace Stage
variable [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {A A' : Stage c F₀ F₁} {cap lo b n u d base l h : ℕ}
variable {es : List Event} {v : State b} {σ₀ : F₀ ≃ Fin n} {σ₁ : F₁ ≃ Fin n}

theorem Commit.machine (hc : A.Commit A' cap es) (hr : 0 < r) (cur : A.q.Cursor lo)
    (inp : Parser.Input v d u (answer (A.liveEntry lo).tape))
    (L : Bank v l u (A.p.tag ∘ A.q.v₀.basic) (A.p.tag ∘ A.q.v₀.free) σ₀)
    (R : Bank v h u (A.p.tag ∘ A.q.v₁.basic) (A.p.tag ∘ A.q.v₁.free) σ₁)
    (labels : v.reg 100 = word b base) (rows : v.reg 102 = word b r)
    (left : v.reg 178 = word b l) (right : v.reg 179 = word b h) :
    let e := A.liveEntry lo
    let out := answer e.tape
    A.liveDispatch lo = some (e.accepted r A.q.labels.length,out) ∧
    ∃ t clocks ps m ms, Stack.exchanges out = some ps ∧ A.q.stream₀ ps = m::ms ∧
      Exec Parser.command v clocks t ∧ clocks ≤ 24*out.length+16 ∧
      Frame v t u out.length ∧ t.reg 170 = word b 0 ∧
      (t.reg 165).val = 4*(A.q.stream₀ ps).length ∧
      Parser.Queue t σ₀ σ₁ u (A.q.stream₀ ps) (A.q.stream₁ ps) ∧
      PivotCache.Labels.Args t base l m.g (σ₀ m.h) ∧
      (t.reg 141).val = A.q.nextCursor lo out ∧
      lo < (t.reg 141).val ∧ (t.reg 141).val ≤ r ∧ A'.q.Cursor (t.reg 141).val ∧
      (∀ side, quantity side e.tape + A'.potential (t.reg 141).val side ≤ A.potential lo side) ∧
      A'.q.v₀ = A.q.v₀.applyLeft (A.q.stream₀ ps) ∧
      A'.q.v₁ = A.q.v₁.applyRight (A.q.stream₁ ps) := by
  intro e out
  have run := A.exact.mp hc.1
  obtain ⟨ps,parse,i,z,k,xs,ins,outs,hi,he,seq,_⟩ := doubling_moves A.q.hp A.q.ht A.q.hl
    A.q.mask A.q.cut hr A.q.grid.left A.q.grid.right A.q.hc₀ A.q.hc₁ run hc.2.1
  obtain ⟨_,play⟩ := A.q.winning_play hr run hc.2.1 parse
  have head : (Stack.back ps.reverse).reverse.head? = some (.source false (A.p.tag (.inr z))) := by
    rw [←he,List.map_cons,basic_left,hi];rfl
  have fresh := play.live .nil (List.mem_reverse.mp (List.mem_of_mem_head? head))
  have le : lo ≤ i.val := by
    by_contra! lt
    apply fresh
    rw [(A.live_total hr cur hc.1).2.2]
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,A.q.past_iff.mpr ⟨i,z,lt,hi,rfl⟩,?_⟩
    simp [Frozen.darkTriple,forgot]
  have parsed : Stack.exchanges out = some ps := by
    rw [(A.live_total hr cur hc.1).2.2,Stack.exchanges,Frozen.dark_read] at parse
    exact parse
  have serve := seq.serve A.q
  dsimp only at serve
  rw [he] at serve
  obtain ⟨⟨len,line⟩,m,ms,w,ws,hm,hw,hg⟩ := serve
  rw [hm,hw] at line
  rw [List.length_reverse,hm] at len
  obtain ⟨t,clocks,cpu,bound,frame,hit,count,queue,ready,cursor⟩ :=
    Parser.success inp (Parser.read_exchanges parsed) L R (fun z => line z u)
      len labels rows left right
  have ncur := A.q.nextCursor_eq le hi parsed head
  rw [hg,←ncur] at cursor
  obtain ⟨live,_,ps',parsed',lhs,rhs,_⟩ := hc.execute hr cur
  obtain rfl := Option.some.inj (parsed.symm.trans parsed')
  refine ⟨live,t,clocks,ps,m,ms,parsed,hm,cpu,bound,frame,hit,?_,?_,ready,cursor,?_⟩
  · rwa [Sheet.stream₀,hm]
  · rwa [Sheet.stream₀,Sheet.stream₁,hm,hw]
  · rw [cursor]
    obtain ⟨up,small,next,pay⟩ := hc.advance_cursor hr cur
    exact ⟨up,small,next,pay,lhs,rhs⟩

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem Restart.machine [Fintype E] (hc : A.Restart A' cap es) (hr : 0 < r) (cur : A.q.Cursor lo)
    (inp : Parser.Input v d u (answer (A.liveEntry lo).tape)) :
    let e := A.liveEntry lo
    let out := answer e.tape
    A.liveDispatch lo = some (e.accepted r A.q.labels.length,out) ∧
    ∃ t clocks, Exec Parser.command v clocks t ∧ clocks ≤ 17*out.length+10 ∧
      Frame v t u out.length ∧ t.reg 170 = word b 1 ∧
      t.reg 141 = word b 0 ∧ A'.q.Cursor (t.reg 141).val := by
  obtain ⟨live,miss,_⟩ := hc.execute hr cur
  obtain ⟨t,clocks,cpu,bound,frame,clear,zero⟩ := Parser.exhausted inp (Parser.read_miss miss)
  refine ⟨live,t,clocks,cpu,bound,frame,clear,zero,?_⟩
  rw [zero,word_val,Nat.zero_mod]
  exact A'.q.cursor_zero

end Stage
end WMI.GX.Net.Priority

