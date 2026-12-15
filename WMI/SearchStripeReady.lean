import WMI.SearchStripeOut

/-! # Emission supplies the weighted loader directory for all future request lists -/
namespace WMI.Search.Stripe
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.GX.Bits WMI.GX.Net.Lane
open WMI.GX.Net
variable {l g m : ℕ} {xs : ℕ → Item} {rows : Node → ℕ}
variable {E K F₀ F₁ : Type} [Field K] {b r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁}
variable {q a p fwd off d out fee n w k z : ℕ} {s t u : State b}
variable {side : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {enc : K ≃ Fin q} {vs : Seen}
open WMI.Search.Nested.Dispatch
variable {M : Gather.Meta} {B : Panel b} {addr inv h : ℕ} {permute : Bool}

structure Pool (A : Priority.Stage c F₀ F₁) (side : Bool) (s : State b)
    (a : ℕ) (rows : Node → ℕ) : Prop where
  index : ∀ v, Caller A side v → ∀ z, v=.source side (A.p.tag z) →
    ∀ i : Fin b, Lane s (a+rows v*planes r) (planes r) i (token A side z)

omit [DecidableEq E] [DecidableEq K] in
theorem broadcast (args : SourceRows.Pins s p q a (planes r) n)
    (data : SourceRows.Tape s p q a (planes r) n xs)
    (small : planes r≤b) (big : 1<b) (len : n<2^b) (fit : a+n*planes r<2^b)
    (image : ∀ v, Caller A side v → ∀ z, v=.source side (A.p.tag z) →
      rows v<n ∧ (xs (rows v)).price=token A side z) :
    ∃ t, Exec SourceRows.code s (n*(10*planes r+11)+1) t ∧
      Parser.Frame s t a (n*planes r) ∧ Pool A side t a rows := by
  obtain ⟨t,go,mem,packet⟩ := SourceRows.run args data small big len fit
  refine ⟨t,go,mem,?_⟩
  constructor
  intro v hv z tag
  obtain ⟨low,eq⟩ := image _ hv _ tag
  rw [←eq]
  exact packet _ low

structure Static (A : Priority.Stage c F₀ F₁) (M : Gather.Meta) (B : Panel b)
    (s : State b) (side permute : Bool) (addr inv h : ℕ) (rows : Node → ℕ) : Prop where
  pin : s.reg (Dual.IDs.inv side)=word b inv
  record : Lanes.Written s (addr+Gather.beginAt side) (M.header B)
  span : addr+Gather.beginAt side+13≤h
  link : ∀ v, Caller A side v → QueryIDs.Slot permute s inv M.remap h v (rows v)
  cols : columns B.slots s B.table
  data : ∀ vs : Seen, (∀ v ∈ vs, Caller A side v) →
    Gather.Operands A B.slots s M.sources M.targets side vs (Gather.rowID rows vs)

theorem Static.directory
    (h₀ : Static A M B s side permute addr inv h rows)
    (call : ∀ v ∈ vs, Caller A side v) :
    Gather.Directory s A side permute M B addr inv h vs rows :=
  ⟨h₀.record,h₀.span,h₀.pin,fun v hv => h₀.link v (call _ hv),h₀.cols,h₀.data vs call⟩

theorem Out.ready (done : Out M B side addr n xs s t)
    (geo : Geom M B side addr n)
    (plan : Plan A side B.slots n xs)
    (width : B.planes=planes r)
    (pre : s.reg (Dual.IDs.inv side)=word b inv)
    (links : ∀ v, Caller A side v → QueryIDs.Slot permute s inv M.remap
      (addr+Gather.beginAt side) v (rows v))
    (pool : Pool A side s M.sources rows)
    (low : ∀ v, Caller A side v → M.sources+rows v*planes r+planes r≤addr+Gather.beginAt side)
    (high : addr+Gather.beginAt side+13≤h) :
    Static A M B t side permute addr inv h rows := by
  have lo := geo.lower
  have mid := geo.mid
  have top := geo.top
  have fit : addr+Gather.beginAt side<2^b := by omega
  have pass := fun z hz => done.mem z (Or.inl hz)
  have table := done.columns
  refine ⟨(done.keep _ (by cases side <;> decide)).trans pre,done.header,high,
    fun v hv => (links v hv).keep fit (by omega) pass,plan.columns table,?_⟩
  rw [width] at table
  intro vs calls
  refine plan.operands table ⟨calls,?_⟩
  intro v hv z tag i
  exact Gather.lane_keep (pool.index _ (calls _ hv) _ tag i) (low _ (calls _ hv)) fit pass

theorem Static.keep
    (built : Static A M B s side permute addr inv h rows)
    (pin : t.reg (Dual.IDs.inv side)=s.reg (Dual.IDs.inv side))
    (fit : h<2^b) (pass : ∀ z : Word b, z.val<h → t.mem z=s.mem z)
    (src : ∀ v, Caller A side v → M.sources+rows v*planes r+planes r≤h)
    (tgt : M.targets+B.slots.k*(1+planes r)≤h)
    (table : B.table+2*(B.slots.k*B.slots.L)≤h) :
    Static A M B t side permute addr inv h rows := by
  have span := built.span
  refine ⟨pin.trans built.pin,Cross.write_frame built.record
    (show addr+Gather.beginAt side+13<2^b by omega)
    (fun z _ hz => pass z (by change z.val<addr+Gather.beginAt side+13 at hz;omega)),
    built.span,fun v hv => (built.link v hv).keep fit le_rfl pass,built.cols.keep table fit pass,?_⟩
  intro vs calls
  apply (built.data vs calls).keep _ tgt fit pass
  intro i hi
  rw [Gather.rowID,dite_eq_left hi]
  exact src _ (calls _ (List.getElem_mem hi))

end WMI.Search.Stripe
