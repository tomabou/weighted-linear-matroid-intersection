import WMI.SearchAtomLow

/-! # Composable cut: full arena and reserved-port frame -/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}
variable {z c da w : ℕ}

theorem across_ports {clocks : ℕ} (run : Exec command s clocks t)
    (j : Reg) (hi : 87 ≤ j.val) : t.reg j=s.reg j := by
  cases run with
  | seq pre go =>
    have keep := PivotCache.Move.Preserves.value (z:=j) go
    have eq := keep (by
      have ne (i : Reg) (low : i.val ≤ 86) : j ≠ i := by rintro rfl;omega
      simp only [code,init,scan,next,ahead,expand,setup,stripes,stripe,header,
        lanes,emit,loadLane,push,bump,block,PivotCache.Move.Preserves]
      repeat' first | constructor | exact ne _ (by decide))
    cases pre with
    | seq init sweep =>
      exact eq.trans ((kept sweep _ (.inr (by omega))).trans (Cross.Filter.preserve init _ (by omega)))

theorem wide {clocks : ℕ}
    (inp : Cross.Filter.Inputs s p n k a d z c da w)
    (text : command.span < 2^b)
    (pre : Exec Cross.Filter.command s clocks t)
    (addr : Word b) (hi : a+(n*k+k*b) ≤ addr.val) : t.mem addr=s.mem addr := by
  have fit : Cross.Filter.command.span < 2^b := by rw [command,Cmd.span] at text; omega
  obtain ⟨u,filter,ready,fr,_⟩ := Cross.Filter.run_filter inp
  obtain ⟨v,_,go,_,_,_,samples,post⟩ := Cross.exec ready
  have unique := run_unique (pre.run_compile fit) ((Exec.seq filter go).run_compile fit)
  rw [unique.2]
  have small := bits_le (Cross.limited samples)
  have sep := inp.separate
  specialize post addr (.inr (by omega)) (.inr (by rw [encode_length,rows_length];omega))
  exact post.trans (fr addr (.inr (by omega)))

theorem carry (h : Work C s p a tableBase src out packets)
    (text : command.span < 2^b)
    (inp : Cross.Filter.Inputs s p (Mask.queries packets).length C.k a d z c da w)
    (clear : Padding C s (Mask.queries packets).length c w) (support : Support)
    (physical : ∀ x ∈ C.cols, ∀ j, ∀ hj : j < (Mask.queries packets).length,
      WMI.GX.Bits.bit
        (Cross.Filter.available s z c da w (C.chunk x*(Mask.queries packets).length+j))
        (C.lane x) = support (Mask.queries packets)[j] x) :
    let n := (Mask.queries packets).length
    let calls := firstRows C.cols support [] packets
    ∃ t cpu, Exec command s cpu t ∧ cpu+1 ≤ cost b d n C.k w packets.length ∧
      Parser.Frame s t p ((out+2*(packets.length+C.k*b))-p) ∧
      calls.length ≤ packets.length+C.k*b ∧
      (t.reg 80).val = calls.length ∧ Lanes.Written t out (words tag calls) := by
  intro n calls
  obtain ⟨v,clocks,rs,pre,_,ready,_,small,_,_⟩ := h.after inp clear
  have size : (interpret C.chunk C.lane C.cols C.k rs packets).length ≤ packets.length+C.k*b := by
    rw [←aligned ready.ordered]
    exact (script_bound _ _ _ ready.ordered).trans (Nat.add_le_add_left small _)
  obtain ⟨t,j,go,_,done,_⟩ := exec ready (by have := h.capacity;omega)
  have run : Exec command s (clocks+j) t := .seq pre go
  obtain ⟨u,k,yes,le,low,bound,cnt,tape⟩ := program h text inp clear support physical
  obtain ⟨rfl,rfl⟩ := run_unique (run.run_compile text) yes
  refine ⟨t,_,run,le,?_,bound,cnt,tape⟩
  intro addr hz
  rcases hz with before | after
  · exact low addr before
  · have := h.gap
    exact (done.2 addr (.inr (by omega))).trans (wide inp text pre addr (by omega))

end WMI.Search.Splice
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}

open Cut
variable {f : Frozen} {top : ℕ} {i : Bool} {seed : Seed} {ss : List Seed}


def Legal (f : Frozen) : Packet → Prop
  | .seed v => f.rank v < f.cut
  | _ => True

def Form (f : Frozen) (x : Skeleton) :=
  ∀ m a, a ∈ (scan x m).1 → Legal f a

theorem Form.join {a y : Skeleton} (x : Form f a) (h : Form f y) :
    Form f (.seq a y) := by
  intro m b hb
  rw [scan,List.mem_append] at hb
  exact hb.elim (x m b) (h _ b)

theorem Form.forest {α : Type} (t : α → Skeleton) (xs : List α)
    (h : ∀ x ∈ xs, Form f (t x)) : Form f (Search.forest t xs) := by
  induction xs with
  | nil => intro m a ha;contradiction
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp h
    exact one.join (ih rest)

theorem Form.print {a : Packet} (h : Legal f a) : Form f (.emit a) := by
  intro m b hb
  cases List.mem_singleton.mp hb
  exact h

theorem Form.high (f : Frozen) (v : Node) : Form f (highTree f.dag v) := by
  induction v using highTree.induct f.dag with
  | case1 v ih =>
    rw [highTree.eq_1]
    intro m
    rw [scan]
    split
    · intro _ ha;contradiction
    · suffices Form f (.seq
        (Search.forest (fun e => .emit (.frame e))
          (opening (fun i t => (f.dag.highMate i t).isSome) v))
        (.seq (Search.forest (fun w : {w // w ∈ f.dag.highChildren v} => highTree f.dag w.val)
          (f.dag.highChildren v).attach)
        (.seq (Search.forest Tree.emit (f.dag.queries v)) (.emit (.frame (.ret v))))))
        from this _
      refine (Form.forest (fun e => .emit (.frame e)) _ (fun e _ => Form.print (a:=.frame e) (f:=f) trivial)).join
        ((Form.forest _ _ (fun w _ => ih w)).join
          ((Form.forest _ _ ?_).join (Form.print (a:=.frame (.ret v)) (f:=f) trivial)))
      intro x hx
      apply Form.print
      cases v with
      | source i g =>
        simp only [Graph.queries,List.mem_singleton] at hx
        subst x;trivial
      | target i g =>
        simp only [Graph.queries,Frozen.dag,Frozen.graph] at hx
        by_cases hm : f.mate i g=true
        · by_cases here : f.cut ≤ f.rank (.source (!i) g)
          · simp [hm,here] at hx
          · simp [hm,here] at hx
            subst x;exact Nat.lt_of_not_ge here
        · simp [hm] at hx

def SplitRoots (f : Frozen) (ss : List Seed) :=
  ∀ a ∈ ss, ∀ v, a.2 = .inr v → f.rank v < f.cut

variable {caps : Budget}

theorem high_legal (h : SplitRoots f ss) (x : Packet)
    (hx : x ∈ highStream f.dag ss m caps) : Legal f x := by
  have safe : Form f (forest (seedPlan f.dag) ss) := by
    apply Form.forest
    rintro ⟨g,w⟩ hw
    rw [seedPlan]
    apply (Form.print (a:=.frame (.marker g)) (f:=f) trivial).join
    cases w with
    | inl v => exact Form.high _ _
    | inr v => exact Form.print (h _ hw v rfl)
  rw [highStream,walk_eq,List.map_id] at hx
  exact safe m x ((Recursive.clip_sublist Packet.cost caps _).subset hx)

theorem all_limited {prior : Seen} (h : ∀ a ∈ xs, Legal f a) :
    ∀ t ∈ firstRows f.dag.columns f.dag.support prior xs, Limited f f.cut t := by
  induction xs generalizing prior with
  | nil => simp [firstRows]
  | cons x xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp h
    cases x with
    | frame => exact List.forall_mem_cons.mpr ⟨trivial,ih rest⟩
    | seed => exact List.forall_mem_cons.mpr ⟨ok,ih rest⟩
    | row r =>
      intro t ht
      rw [firstRows,List.mem_append] at ht
      rcases ht with hit|hit
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
        have hcol := (List.mem_filter.mp (List.mem_filter.mp hv).1).1
        change f.rank v < f.cut
        exact of_decide_eq_true (List.mem_filter.mp hcol).2
      · exact ih rest _ hit

end WMI.Search.Atom
