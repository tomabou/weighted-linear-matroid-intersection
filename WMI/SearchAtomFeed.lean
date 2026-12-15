import WMI.SearchAtomFrame

/-!
# A composed packed search over two atomic siblings

The matrix loader supplies cell operands at the postorder requests,
not token responses, a list of edges, or the length of the lower
stream. Its cost is a separate summand. Both children operate on the
very same state threaded through the packed filter, compressor and
two-word splicer.
-/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}

open Cut
variable {f : Frozen} {top : ℕ} {i : Bool} {seed : Seed} {ss : List Seed}


variable {caps : Budget} {C : Slots b} {base out tbl w : ℕ}

structure Return (J : Job) (s : State b) (out d : ℕ) (caps : Budget) : Prop where
  input : s.reg 87=word b out
  flags : s.reg 88=word b J.a
  marks : s.reg 89=word b J.z
  dest : s.reg 90=word b d
  left : s.reg 91=word b (caps false)
  right : s.reg 92=word b (caps true)

def back : List Op :=
  [.mov 0 87,.mov 1 80,.mov 2 90,.mov 4 88,.mov 5 89,.mov 22 91,.mov 23 92]

def Known (J : Job) (s : State b) (f : Frozen) (v : Node) :=
  At J s (lowMode f) (.plain v) v ∧ At J s (lowMode f) (.cross v) v

structure Reserve (J : Job) (s : State b) (f : Frozen) (C : Slots b)
    (p out d : ℕ) (caps : Budget) (xs : List Packet) : Prop extends Return J s out d caps where
  seeds : ∀ v, .seed v ∈ xs → Known J s f v
  cols : ∀ v ∈ C.cols, Known J s f v
  labels : J.a+32*J.n ≤ p
  free : out+2*(xs.length+C.k*b) ≤ J.z
  blank : Marks J s []
  gap : J.z+8*J.n ≤ d
  room : d+10*(xs.length+C.k*b) < 2^b
  limit : ∀ i, caps i < 2^b

theorem known (ss : ∀ v, .seed v ∈ xs → Known J s f v)
    (cs : ∀ v ∈ C.cols, Known J s f v) {old : Seen} :
    ∀ t ∈ firstRows C.cols f.dag.support old xs, Entry J s (lowMode f) t := by
  induction xs generalizing old with
  | nil => simp [firstRows]
  | cons x xs ih =>
    have nxt := @ih (fun v h => ss v (List.mem_cons_of_mem _ h))
    cases x with
    | frame => exact List.forall_mem_cons.mpr ⟨trivial,nxt⟩
    | seed v => exact List.forall_mem_cons.mpr ⟨(ss v (List.mem_cons_self ..)).1,nxt⟩
    | row r =>
      intro t ht
      rw [firstRows,List.mem_append] at ht
      rcases ht with hit|hit
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
        exact (cs v (List.mem_filter.mp (List.mem_filter.mp hv).1).1).2
      · exact nxt _ hit

theorem Entry.low {x : Token} (h : Entry J s desc x)
    (size : J.a+32*J.n ≤ p) (fit : p < 2^b)
    (unchanged : ∀ q : Word b, q.val < p → t.mem q=s.mem q) :
    Entry J t desc x := by
  cases x with
  | keep => trivial
  | plain v | cross v =>
    obtain ⟨small,read⟩ := h
    have := knd_small v
    refine ⟨small,?_⟩
    rw [unchanged _ (by simp only [tag];rw [word_exact (by omega)];omega)]
    exact read

theorem Return.go {cpu : ℕ} (h : Return J s out d caps)
    (go : Exec Splice.command s cpu t) : Return J t out d caps := by
  constructor <;> rw [across_ports go _ (by decide)]
  · exact h.input
  · exact h.flags
  · exact h.marks
  · exact h.dest
  · exact h.left
  · exact h.right

def siblings := Cmd.seq Splice.command (.seq (block back) finish)

variable {z flags da shift : ℕ}

theorem siblings_exec (work : Work C s p a tbl base out xs)
    (text : Splice.command.span < 2^b)
    (inp : Cross.Filter.Inputs s p (Mask.queries xs).length C.k a shift z flags da w)
    (clear : Padding C s (Mask.queries xs).length flags w)
    (physical : ∀ x ∈ C.cols, ∀ j, ∀ hj : j < (Mask.queries xs).length,
      WMI.GX.Bits.bit
        (Cross.Filter.available s z flags da w (C.chunk x*(Mask.queries xs).length+j))
        (C.lane x) = f.dag.support (Mask.queries xs)[j] x)
    (res : Reserve J s f C p out d caps xs) (order : C.cols=f.dag.columns)
    (low : SilentBelow f) (legal : ∀ a ∈ xs, Legal f a) :
    let n := (Mask.queries xs).length
    let calls := firstRows f.dag.columns f.dag.support [] xs
    ∃ t cpu, Exec siblings s cpu t ∧
      cpu ≤ Splice.cost b shift n C.k w xs.length + 214*calls.length+18 ∧
      calls.length ≤ xs.length+C.k*b ∧
      Concludes t d (output caps f calls) ∧
      (∀ z : Word b, z.val < p → t.mem z=s.mem z) := by
  intro n calls
  have sep := inp.separate
  have cap := inp.capacity
  have gap := work.gap
  have free := res.free
  have high := res.room
  have divided := res.gap
  obtain ⟨v,cpu,go,time,frame,length,count,tape⟩ :=
    Splice.carry work text inp clear f.dag.support physical
  rw [order] at length count tape
  change calls.length ≤ _ at length
  have ports := res.toReturn.go go
  let u := execute back v
  have normal (z : Word b) (hz : z.val < p) : u.mem z=s.mem z := frame z (.inl hz)
  have blank : Marks J u [] := by
    intro x hx
    have bd := inside hx
    change v.mem _ = _ ↔ _
    rw [frame _ (.inr (by rw [word_exact (by omega)];omega))]
    exact res.blank _ hx
  have headers : ∀ x ∈ calls, Entry J u (lowMode f) x := by
    intro x hx
    apply Entry.low _ res.labels (by omega) normal
    unfold calls at hx
    rw [←order] at hx
    exact known res.seeds res.cols _ hx
  have input : Args J u out d (lowMode f) calls [] := by
    refine ⟨⟨written_same (s:=v) rfl tape,headers,res.labels.trans (by omega),
      by omega,divided,by omega⟩,ports.input,?_,ports.dest,ports.flags,ports.marks,blank,
      work.widthOK,by omega⟩
    change v.reg 80 = _
    unfold calls;rw [←count,word_round]
  have limit : BudgetInput u caps := ⟨ports.left,ports.right,res.limit⟩
  obtain ⟨t,k,ex,le,ok,fr⟩ := finish_exec low (all_limited legal) input limit
  refine ⟨t,_,.seq go (.seq (block_exec _ _) ex),?_,length,ok,
    fun z hz => (fr z (by omega)).trans (normal z hz)⟩
  rw [show back.length=7 from rfl]
  unfold n calls at *
  omega

end WMI.Search.Atom
