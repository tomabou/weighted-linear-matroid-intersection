import WMI.SearchTallPresent

/-!
# A native tall-oriented right `Dual.Load` from the VBank frame

The marker list still drives ID selection and pruning. Even a mixed
chronological batch needs just one selected tape, shared between the
coefficient gather and the comparator. The caller owes an address and
price plan and the multiplication bound, not the answer of a graph query.
-/
namespace WMI.Search.Gather.Tall
open WMI.Search.Gather.Numeric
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
variable {inner : Cmd} {W : Warp} {U : Site} {before lo inv : ℕ}
variable {vt : ℕ} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}

variable [DecidableEq E] [DecidableEq K]

def probe (enc : K ≃ Fin q) (inner : Cmd) :=
  load true false (Numeric.code true (command enc inner))

set_option maxHeartbeats 1000000 in
theorem install
    (source : TwinDual.VBank.Live P book origin H hb perm)
    (abi : Z=TwinDual.VBank.Z P r n H perm)
    (aligned : Twin.Aligned π σ τ book A)
    (size : 2^H≤n+2) (hcell : P.cell n≤h)
    (lanes : B.slots.L=2^H)
    (order : Ordered A π Z B.slots true (before*B.slots.L+U.off) amount)
    (interval : before*B.slots.L+U.off+amount≤r)
    (deck : Deck origin true addr (book.cache true).history.length B.slots.L amount
      (location Z U (TwinDual.VBank.addr P n true) q H g g' before))
    (price : Stripe.Static A M B origin true false addr (pointer Z true) h (Numeric.rows book Z true))
    (calls : ∀ v ∈ Dual.inputs true ys, Stripe.Caller A true v)
    (geo : Layout A enc M B U.out h d f true (Dual.inputs true ys)
      (rowID (Numeric.rows book Z true) (Dual.inputs true ys)))
    (gap : Gap b M addr h (Dual.inputs true ys).length B.flags true)
    (budget : Budget inner enc origin (location Z U (TwinDual.VBank.addr P n true) q H g g' before)
      M h B.flags fee (Dual.inputs true ys).length (book.cache true).history.length
      B.slots.k amount H (rowID (Numeric.rows book Z true) (Dual.inputs true ys)))
    (paid : 21*ys.length+24+fee+lateCost B (Dual.inputs true ys).length ≤
      B.loadCost ys.length (Dual.inputs true ys).length)
    (bottom : h≤lo) (leased : lo≤M.line) (input : p+2*ys.length≤lo)
    (width : 20<2^b) :
    Dual.Load (probe enc inner) Trials.shield origin h B p addr lo d f true ys := by
  have directory := price.directory calls
  obtain ⟨low,cell⟩ := axes_low source size hcell
  have present : TwinDual.Present P Z book origin H hb := by rw [abi];exact source.axes
  have img : ReverseV.Image enc (reverseCache book Z) origin (TwinDual.VBank.addr P n true) H hb := by
    rw [abi];exact source.factor true
  rw [←abi] at low
  let R : Fin (Dual.inputs true ys).length → Fin (cols r n) := chosen Z aligned calls
  let D := crop (transposed (reverseCache book Z)) R before U.off B.slots.L B.slots.k amount
  have len : D.history.length=(book.cache true).history.length :=
    (pull_length _ _).trans ((transposed_length _).trans (permute_length _ _))
  rw [←len] at deck
  refine loader (D:=D) (op:=Numeric.code true (command enc inner)) geo directory
    (right_agrees present aligned calls order) ?_ paid bottom leased input width
  have prov := right (U:=U) (before:=before) R (chosen_eq Z aligned calls) present low img cell
    lanes interval rfl budget
  have result := Numeric.native (D:=D) (B:=B) (op:=command enc inner) gap deck prov
  exact result

end WMI.Search.Gather.Tall
