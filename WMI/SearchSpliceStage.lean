import WMI.SearchSplicePorts

/-! # Full packed crossing and splicing execution -/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}

variable {z c da w : ℕ}

theorem program (h : Work C s p a tableBase src out packets)
    (text : command.span < 2^b)
    (inp : Cross.Filter.Inputs s p (Mask.queries packets).length C.k a d z c da w)
    (clear : Padding C s (Mask.queries packets).length c w) (support : Support)
    (physical : ∀ x ∈ C.cols, ∀ j, ∀ hj : j < (Mask.queries packets).length,
      WMI.GX.Bits.bit
        (Cross.Filter.available s z c da w (C.chunk x*(Mask.queries packets).length+j))
        (C.lane x) = support (Mask.queries packets)[j] x) :
    let n := (Mask.queries packets).length
    let calls := firstRows C.cols support [] packets
    ∃ t cpu, run (compile command) cpu (word b 0) s = some t ∧
      cpu ≤ cost b d n C.k w packets.length ∧
      (∀ addr : Word b, addr.val < p → t.mem addr = s.mem addr) ∧
      calls.length ≤ packets.length+C.k*b ∧
      (t.reg 80).val = calls.length ∧ Lanes.Written t out (words tag calls) := by
  intro n calls
  obtain ⟨v,clocks,rs,pre,price,ready,size,small,frame,eq,u,data,masks⟩ :=
    h.after inp clear
  have matrix (x : Node) (hx : x ∈ C.cols) :
      Mask.samples u (C.lane x) (p+C.chunk x*n) n =
        (Mask.queries packets).map (fun row => support row x) := by
    have z' := Cross.Filter.samples_of (s:=u) (i:=C.lane x) (p:=p+C.chunk x*n)
      (flags:=(Mask.queries packets).map (fun row => support row x)) (by
        intro j hj
        rw [List.length_map] at hj
        have cap := Nat.mul_le_mul_right n (show C.chunk x+1 ≤ C.k from C.limit _ hx)
        rw [Nat.succ_mul] at cap
        rw [Nat.add_assoc,data _ (by change C.chunk x*n+j < C.k*n;change j<n at hj;omega),
          List.getElem_map]
        exact physical _ hx _ hj)
    rw [List.length_map] at z';exact z'
  have view : interpret C.chunk C.lane C.cols C.k rs packets = calls := by
    rw [eq]
    refine (translate C.chunk C.lane C.cols v p n C.k 0 packets C.limit).trans ?_
    unfold calls
    apply Mask.decode_blocks
    intro x hx
    rw [Nat.add_zero,masks _ (C.limit x hx),matrix _ hx]
    rfl
  have bound : calls.length ≤ packets.length+C.k*b := by
    rw [←view,←aligned ready.ordered]
    exact (script_bound _ _ _ ready.ordered).trans (Nat.add_le_add_left small _)
  have room := h.capacity
  obtain ⟨t,k,go,hk,done,ct⟩ := Splice.exec ready (by rw [view];omega)
  rw [view] at done ct
  have sep := inp.separate
  have gap := h.gap
  refine ⟨t,_,(Exec.seq pre go).run_compile text,?_,?_,bound,ct,done.1⟩
  · unfold cost fee at *
    rw [size] at hk
    unfold n at *
    omega
  · intro addr hi
    exact (done.2 addr (.inl (by omega))).trans (frame addr hi)

end WMI.Search.Splice

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice WMI.RAM WMI.GX.Bits WMI.GX.Net.Lane
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A A' : Stage c F₀ F₁} {lo b k base keys p n N cap l h : ℕ} {s : State b}
variable {a z g da d : ℕ} {codec : Packed.Codec K} {v w : Node}


theorem spliced_epoch (A : Stage c F₀ F₁) (caps : Budget) (lo : ℕ)
    (C : Slots b) (order : C.cols=A.q.graph.dag.columns) {src tableBase out : ℕ}
    (text : Splice.command.span < 2^b)
    (inp : Cross.Filter.Inputs s p (A.splitRows caps lo).length C.k a d z g da (planes r))
    (h : Splice.Work C s p a tableBase src out (A.splitCalls caps lo))
    (clear : Splice.Padding C s (A.splitRows caps lo).length g (planes r))
    (cells : ∀ x ∈ C.cols, ∀ j, ∀ hj : j < (A.splitRows caps lo).length,
      let pos := C.chunk x*(A.splitRows caps lo).length+j
      Cell A codec s (z+pos*da) (g+pos*(1+2*planes r)) (C.lane x) (A.splitRows caps lo)[j] x) :
    let n := (A.splitRows caps lo).length
    let packets := A.splitCalls caps lo
    let graph := A.q.graph.dag
    ∃ t cpu tokens, run (compile Splice.command) cpu (word b 0) s = some t ∧
      cpu ≤ Splice.cost b d n C.k (planes r) packets.length ∧
      (∀ addr : Word b, addr.val < p → t.mem addr = s.mem addr) ∧
      tokens.length ≤ packets.length+C.k*b ∧
      (t.reg 80).val = tokens.length ∧ Lanes.Written t out (words Splice.tag tokens) ∧
      tokens = firstRows graph.columns graph.support [] packets ∧
      Search.commit caps (clip Search.total caps (lowerPass (lowBody graph) [] caps tokens)) =
        epoch caps graph (A.q.active lo) [] [] := by
  intro n packets graph
  obtain ⟨t,cpu,run,price,fr,lim,len,written⟩ :=
    Splice.program h text inp clear graph.support (by
      intro x hx j hj
      have hc : x ∈ A.q.graph.dag.columns := by rwa [←order]
      exact (cells x hx j hj).exact (List.mem_filter.mp hc).1)
  refine ⟨t,cpu,_,run,price,fr,lim,len,written,?_,?_⟩
  · rw [order]
  · rw [order];rfl

end WMI.GX.Net.Priority.Stage
