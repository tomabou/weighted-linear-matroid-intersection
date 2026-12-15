import WMI.SearchNumericPresent

/-!
# Concrete, bidirectional, charged crossing command

The input is a suspended `TwinDual.Present`, order and price metadata,
a physical lease and a matrix multiplication contract. In particular
no support cells, selected row IDs, call lengths, exchange values, or
list of nonzero entries must be resident before the step.
-/
namespace WMI.Search.Gather.Numeric
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock WMI.PivotCache.Seed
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

def command (side : Bool) (enc : K ≃ Fin q) (inner : Cmd) :=
  load side false (code side (product side enc inner))

structure Descriptor (enc : K ≃ Fin q) (A : WMI.GX.Net.Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (book : Twin.Book K r n) (Z : TwinDual.Layout r n)
    (origin : State b) (g g' H : ℕ) (M : Meta) (U : Site) (B : Panel b)
    (side : Bool) (addr h before amount : ℕ) : Prop where
  stop : TwinDual.stop Z q H≤h
  lanes : B.slots.L=2^H
  order : Ordered A π Z B.slots side (before*B.slots.L+U.off) amount
  length : before*B.slots.L+U.off+amount ≤ if side then r else cols r n
  radix : side=true → Slice.Coordinate origin U.radix (cols r n) B.slots.L 0 ∧
    U.radix+2*(cols r n)≤h
  deck : Deck origin side addr (book.cache side).history.length B.slots.L amount
    (location Z U q B.slots.L g g' before side)
  price : Stripe.Static A M B origin side false addr (pointer Z side) h (rows book Z side)

theorem install (present : TwinDual.Present P Z book origin H hb)
    (aligned : Twin.Aligned π σ τ book A)
    (dir : Descriptor enc A π book Z origin g g' H M U B side addr h before amount)
    (calls : ∀ v ∈ Dual.inputs side ys, Stripe.Caller A side v)
    (geo : Layout A enc M B U.out h d f side (Dual.inputs side ys)
      (rowID (rows book Z side) (Dual.inputs side ys)))
    (gap : Gap b M addr h (Dual.inputs side ys).length B.flags side)
    (res : Resources enc side inner origin (location Z U q B.slots.L g g' before side)
      M h B.flags fee (Dual.inputs side ys).length (book.cache side).history.length
      B.slots.k B.slots.L amount (cols r n)
      (rowID (rows book Z side) (Dual.inputs side ys)))
    (paid : 21*ys.length+24+fee+lateCost B (Dual.inputs side ys).length ≤
      B.loadCost ys.length (Dual.inputs side ys).length)
    (bottom : h≤lo) (leased : lo≤M.line) (input : p+2*ys.length≤lo)
    (width : 20<2^b) :
    Dual.Load (command side enc inner) Trials.shield origin h B p addr lo d f side ys := by
  have directory := dir.price.directory calls
  have metadata := dir.deck
  cases side
  · let R : Fin (Dual.inputs false ys).length → Fin r := chosen Z aligned calls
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
  · let R : Fin (Dual.inputs true ys).length → Fin (cols r n) := chosen Z aligned calls
    let D := crop (transposed (reverseCache book Z)) R before U.off B.slots.L B.slots.k amount
    have len : D.history.length=(book.cache true).history.length :=
      (pull_length _ _).trans ((transposed_length _).trans (permute_length _ _))
    rw [←len] at metadata
    refine loader (D:=D) (op:=code true (product true enc inner)) geo directory (right_agrees present aligned calls dir.order) ?_ paid
      bottom leased input width
    have prov := right_core (U:=U) (before:=before) R (chosen_eq Z aligned calls) present dir.stop dir.lanes
      dir.length rfl (dir.radix rfl).1 (dir.radix rfl).2 res
    have result := native (D:=D) (B:=B) (op:=product true enc inner) gap metadata prov
    exact result

end WMI.Search.Gather.Numeric
