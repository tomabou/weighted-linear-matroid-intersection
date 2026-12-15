import WMI.SearchNumericFlexible

/-!
# Concrete, bidirectional, charged crossing command

The input is a suspended `TwinDual.Present`, order and price metadata,
a physical lease and a matrix multiplication contract. In particular
no support cells, selected row IDs, call lengths, exchange values, or
list of nonzero entries must be resident before the step.
-/
namespace WMI.Search.Gather.Numeric.Flexible
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock WMI.PivotCache.Seed
open WMI.Search.Gather.Numeric
open WMI.Search.Gather.Numeric
variable {E K F₀ F₁ : Type} [Field K] {b h q a p k w d n r m L H valid addr amount off fee : ℕ}
variable {g g' : ℕ} {η : ℝ} {enc : K ≃ Fin q} {P : Twin.Engines enc η g g'}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
variable {s t origin : State b} {side : Bool} {pass : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {vs : Seen} {C : Slots b} {v x : Node}
variable {inner : Cmd} {T : Warp} {U : Site} {before lo inv : ℕ}
variable [DecidableEq E] [DecidableEq K]

variable {raw : ℕ} {K₀ : Cache K r n} {ids : ℕ → ℕ}
variable {hL : 0<L} {hb' : L≤b}

structure Resources (enc : K ≃ Fin q) (side : Bool) (inner : Cmd)
    (origin : State b) (T : Warp) (M : Meta)
    (h d fee n m k L amount c : ℕ) (ids : ℕ → ℕ) : Prop where
  table : IndexCopy.Index origin T.table (max m (max n k)) id
  budget : 0<n → ∀ p, k=p+1 → ∃ (N space valid : ℕ) (quota : ℝ),
    amount=p*L+valid ∧
    Room b q h d N space T M n m p L valid ids ∧
    (if side then ReverseGather.Room b q c L T.vp T.vs T.radix M.line T.lease n m ids
     else IndexCopy.RectRoom b q T.lp M.line T.table T.ls q T.lease n m ids id) ∧
    Kernel inner enc b N space T n m k quota ∧
    (product side enc inner).span<2^b ∧
    quota+(overhead side q n m k:ℝ)+129≤(fee:ℝ)

omit [DecidableEq K] in
theorem Resources.move {nc : ℕ} (res : Resources enc side inner origin T M h d fee n m k L amount nc ids)
    (fr : s.mem=origin.mem) : Resources enc side inner s T M h d fee n m k L amount nc ids :=
  ⟨fun i hi => (congrFun fr _).trans (res.table i hi),res.budget⟩

omit [DecidableEq K] in
theorem normalCore (R : Fin m → Fin r) (map : ∀ i : Fin m, ids i.val=(R i).val)
    (interval : before*L+U.off+amount≤n)
    (data : Mirror.Ready enc K₀ origin hL hb' raw)
    (low : Start.offset (Mirror.head raw r) q r n L≤h)
    (shape : T=U.fwd raw q r n L before)
    (res : Resources enc false inner origin T M h d fee m K₀.history.length k L amount n ids)
    (hn : 0<m) (hk : 0<k) :
    Core (product false enc inner) origin M T h d amount fee enc
      (crop K₀ R before U.off L k amount) ids := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨N,space,valid,quota,rfl,room,extra,kern,text,price⟩ := res.budget hn p rfl
  have len : (crop K₀ R before U.off L (p+1) (p*L+valid)).history.length = K₀.history.length :=
    pull_length _ _
  have table := res.table
  rw [←len] at room extra kern price table
  exact forward R map interval data low shape rfl room extra table kern text price

omit [DecidableEq K] in
theorem left_core (R : Fin m → Fin r)
    (map : ∀ i : Fin m, pass i.val=(R i).val)
    (present : TwinDual.Present P Z book origin H hb)
    (low : TwinDual.stop Z q H≤h)
    (lanes : L=2^H)
    (interval : before*L+U.off+amount≤cols r n)
    (shape : T=location Z U q L g g' before false)
    (res : Resources enc false inner origin T M h d fee m
      (book.cache false).history.length k L amount (cols r n) pass)
    (hn : 0<m) (hk : 0<k) :
    Core (product false enc inner) origin M T h d amount fee enc
      (crop (forwardCache book Z) R before U.off L k amount) pass := by
  subst L
  obtain ⟨v,mem,saved⟩ := parked (present.one false).packed
  apply Core.move _ mem
  refine normalCore R map interval saved (temp_low present low false) shape ?_ hn hk
  rw [forwardCache,permute_length]
  exact res.move mem

theorem install (present : TwinDual.Present P Z book origin H hb)
    (aligned : Twin.Aligned π σ τ book A)
    (dir : Descriptor enc A π book Z origin g g' H M U B false addr h before amount)
    (calls : ∀ v ∈ Dual.inputs false ys, Stripe.Caller A false v)
    (geo : Layout A enc M B U.out h d f false (Dual.inputs false ys)
      (rowID (rows book Z false) (Dual.inputs false ys)))
    (gap : Gap b M addr h (Dual.inputs false ys).length B.flags false)
    (res : Resources enc false inner origin (location Z U q B.slots.L g g' before false)
      M h B.flags fee (Dual.inputs false ys).length (book.cache false).history.length
      B.slots.k B.slots.L amount (cols r n)
      (rowID (rows book Z false) (Dual.inputs false ys)))
    (paid : 21*ys.length+24+fee+lateCost B (Dual.inputs false ys).length ≤
      B.loadCost ys.length (Dual.inputs false ys).length)
    (bottom : h≤lo) (leased : lo≤M.line) (input : p+2*ys.length≤lo)
    (width : 20<2^b) :
    Dual.Load (command false enc inner) Trials.shield origin h B p addr lo d f false ys := by
  have directory := dir.price.directory calls
  have metadata := dir.deck
  let R : Fin (Dual.inputs false ys).length → Fin r := chosen Z aligned calls
  let D := crop (forwardCache book Z) R before U.off B.slots.L B.slots.k amount
  have len : D.history.length=(book.cache false).history.length :=
    (pull_length _ _).trans (permute_length _ _)
  rw [←len] at metadata
  refine loader (D:=D) (op:=code false (product false enc inner)) geo directory (left_agrees present aligned calls dir.order) ?_ paid
    bottom leased input width
  have prov := left_core (U:=U) (before:=before) R (chosen_eq Z aligned calls) present dir.stop dir.lanes
    dir.length rfl res
  have result := native (D:=D) (B:=B) (op:=product false enc inner) gap metadata prov
  exact result

end WMI.Search.Gather.Numeric.Flexible
