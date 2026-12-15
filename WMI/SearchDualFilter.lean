import WMI.SearchDualOrder

/-!
# Computing one oriented channel on its actual request rows

Each side owns a disjoint pair of work zones. The response representation
is the packed list of set-bit coordinates, not a list of all supported
cells. Its length counts exactly the rectangles of that side.
-/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

variable {a' p' q' d' z w m : ℕ} {B : Nested.Dispatch.Panel b}

structure Deck (C : Slots b) (s : State b) (a p d : ℕ) (rs : Parts) : Prop where
  data : Lanes.Written s p (Cross.encode rs)
  table : Splice.columns C s a
  low : a+2*(C.k*C.L) ≤ d
  gap : p+(Cross.encode rs).length ≤ d
  fit : d < 2^b
  stripes : C.k < 2^b

theorem Deck.frame (h : Deck C s a p d rs)
    (lo : d ≤ d') (fit : d' < 2^b)
    (fr : ∀ z : Word b, z.val<d → t.mem z=s.mem z) : Deck C t a p d' rs := by
  have gap := h.gap
  exact ⟨write_frame h.data (by omega) (fun z _ hz => fr z (by omega)),
    h.table.keep h.low h.fit fr,h.low.trans lo,h.gap.trans lo,fit,h.stripes⟩

structure Image (B : Nested.Dispatch.Panel b) (s : State b) (d : ℕ)
    (f : Frozen) (i : Bool) (ys : List Packet) : Prop where
  /-- Spent or inactive labels can remain as holes in the Step-entry
  order. Only actual source rows must see the same ordered target list. -/
  order : ∀ v ∈ Dual.inputs i ys, table B.slots.cols f.dag.support v =
    table f.dag.columns f.dag.support v
  inputs : Cross.Filter.Inputs s B.mask (Dual.inputs i ys).length B.slots.k
    B.lanes B.shift B.fields B.flags B.stride B.planes
  holes : Padding B.slots s (Dual.inputs i ys).length B.flags B.planes
  cells : ∀ x ∈ B.slots.cols, ∀ j, ∀ hj : j < (Dual.inputs i ys).length,
    WMI.GX.Bits.bit (Cross.Filter.available s B.fields B.flags B.stride B.planes
      (B.slots.chunk x*(Dual.inputs i ys).length+j)) (B.slots.lane x) =
      f.dag.support (Dual.inputs i ys)[j] x
  table : columns B.slots s B.table
  low : B.table+2*(B.slots.k*B.slots.L) ≤ B.mask
  room : B.lanes+((Dual.inputs i ys).length*B.slots.k+B.slots.k*b) ≤ d
  fit : d < 2^b

def filterFee (B : Nested.Dispatch.Panel b) (i : Bool) (ys : List Packet) :=
   Cross.Filter.cost b B.shift (inputs i ys).length B.slots.k B.planes

theorem matrix (h : Image B s d f i ys) :
    let n := (inputs i ys).length
    let C := B.slots
    ∃ t cpu rs, Exec Cross.Filter.command s cpu t ∧ cpu+1 ≤ filterFee B i ys ∧
      Deck C t B.table B.lanes d rs ∧ Ready f i C [] ys rs ∧
      rs.length=n*C.k ∧ bits rs ≤ C.k*b ∧
      (∀ z : Word b, z.val < B.mask ∨ d ≤ z.val → t.mem z=s.mem z) ∧
      ∀ j : Reg, 72 ≤ j.val → t.reg j=s.reg j := by
  intro n C
  obtain ⟨u,filterRun,args,fr,ans⟩ := Cross.Filter.run_filter h.inputs
  obtain ⟨t,cpu,go,hc,ptr,written,masks,post⟩ := Cross.exec args
  let rs := Cross.rows t B.mask n C.k n
  have limited : bits rs ≤ C.k*b := bits_le (Cross.limited masks)
  have size : rs.length=n*C.k := rows_length _ _ _ _ _
  have register (j : Reg) (hj : 72 ≤ j.val) : t.reg j=s.reg j := by
    rw [kept go _ (.inr hj),Cross.Filter.preserve filterRun _ (by omega)]
  have sep := h.inputs.separate
  have gap := h.room
  have cap := h.fit
  change B.lanes+(n*C.k+C.k*b) ≤ d at gap
  change B.mask+C.k*n ≤ B.lanes at sep
  have frame (z : Word b) (hz : z.val < B.mask ∨ d≤z.val) : t.mem z=s.mem z := by
    rw [Nat.mul_comm C.k n] at sep
    refine (post z ?_ ?_).trans (fr z ?_)
    · rw [Nat.mul_comm];change _ ∨ B.mask+n*C.k ≤ _;omega
    · change _ ∨ B.lanes+(Cross.encode rs).length ≤ _
      rw [encode_length,size];omega
    · rw [Nat.mul_comm];change _ ∨ B.mask+n*C.k ≤ _;omega
  have widthK : C.k < 2^b := h.inputs.stripes ▸ (s.reg 6).isLt
  have hi : B.mask < 2^b := by omega
  have sq (x : Node) (hx : x ∈ C.cols) :
      Mask.samples u (C.lane x) (B.mask+C.chunk x*n) n =
        (inputs i ys).map (fun row => f.dag.support row x) := by
    have e := Cross.Filter.samples_of (s:=u) (i:=C.lane x) (p:=B.mask+C.chunk x*n)
      (flags:=(inputs i ys).map (fun row => f.dag.support row x)) (by
        intro j hj
        rw [List.length_map] at hj
        have small := Nat.mul_le_mul_right n (show C.chunk x+1 ≤ C.k from C.limit x hx)
        rw [Nat.succ_mul] at small
        rw [Nat.add_assoc,ans _ (by change C.chunk x*n+j < C.k*n;change j<n at hj;omega),
          List.getElem_map]
        exact h.cells _ hx _ hj)
    rw [List.length_map] at e;exact e
  refine ⟨t,_,rs,.seq filterRun go,?_,?_,?_,size,limited,frame,register⟩
  · simp only [filterFee,Cross.Filter.cost]
    unfold C n at *
    omega
  · exact ⟨written,h.table.keep h.low hi (fun z hz => frame z (.inl hz)),
      h.low.trans (by omega),by rw [encode_length,size];omega,cap,widthK⟩
  · apply measured h.order
      ((h.holes.valid ans).sweep masks)
    intro x hx
    exact (masks _ (C.limit x hx) (C.lane x)).trans (congrArg (Mask.hits false) (sq x hx))

end WMI.Search.Dual
