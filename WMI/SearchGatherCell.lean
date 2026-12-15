import WMI.SearchGatherLoop
import WMI.PivotCrossStage

/-!
# From actual gathered price planes and the corrected field stripe to support

The same source IDs index the chronological numerical block and the
broadcast slots. A target mask is per stripe, not per source-target pair.
-/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.GX.Bits WMI.GX.Net.Lane
open WMI.PivotCache.CrossBlock WMI.Search.Nested.Dispatch
variable {E K F₀ F₁ : Type} [Field K] {b r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁} {B : Panel b}
variable {q a p fwd off d out fee n w k z : ℕ} {s t u : State b}
variable {side : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {enc : K ≃ Fin q} {vs : Seen}

def sourceSerial (side : Bool) (prices : Fin r → ℤ) (j : Fin r) (x : ℤ) :=
  serial prices (if side then x else prices j)

structure Operands (A : WMI.GX.Net.Priority.Stage c F₀ F₁) (C : Slots b) (s : State b)
    (a p : ℕ) (side : Bool) (vs : Seen) (ids : ℕ → ℕ) : Prop where
  actual : ∀ x ∈ C.cols, x ∈ A.q.graph.cols
  padding : ∀ j<C.k, ∀ lane : Fin b, bit (s.mem (word b (p+j*(1+planes r)))) lane=true →
    Inside C j lane.val
  active : ∀ x ∈ C.cols, ∀ v ∈ vs,
    bit (s.mem (word b (p+C.chunk x*(1+planes r)))) (C.lane x) = true ↔
      ∃ value prices j price, A.pairData v x value prices j price
  rows : ∀ x ∈ C.cols, ∀ i, ∀ hi : i<vs.length,
    ∀ value prices j price, A.pairData vs[i] x value prices j price →
    ∀ lane : Fin b, WMI.GX.Bits.Lane s (a+ids i*planes r) (planes r) lane
      (sourceSerial side prices j price)
  targets : ∀ x ∈ C.cols, ∀ v ∈ vs,
    ∀ value prices j price, A.pairData v x value prices j price →
    WMI.GX.Bits.Lane s (p+C.chunk x*(1+planes r)+1) (planes r) (C.lane x)
      (sourceSerial (!side) prices j price)

theorem Cell.prices {i : Fin b} {active : Word b} {prices : Fin r → ℤ} {j : Fin r} {x : ℤ}
    (h : Cell side s t a p (planes r) d active)
    (src : WMI.GX.Bits.Lane s a (planes r) i (sourceSerial side prices j x))
    (tgt : WMI.GX.Bits.Lane s p (planes r) i (sourceSerial (!side) prices j x)) :
    Cross.Filter.Prices t d i prices j x := by
  intro l hl
  rw [(h.bits _ hl).1,(h.bits _ hl).2]
  cases side
  · exact ⟨src.2 _ hl,tgt.2 _ hl⟩
  · exact ⟨tgt.2 _ hl,src.2 _ hl⟩

def Agrees (A : WMI.GX.Net.Priority.Stage c F₀ F₁) (C : Slots b) (vs : Seen)
    (D : WMI.PivotCache.Cache K vs.length (C.k*C.L)) :=
  ∀ x, ∀ hx : x ∈ C.cols, ∀ i, ∀ hi : i<vs.length,
    ∀ value prices j price, A.pairData vs[i] x value prices j price →
      D.eval ⟨i,hi⟩ ⟨C.key x, Address.digit_lt (C.limit x hx) (C.bounded x hx)⟩ =
        value

variable {D : WMI.PivotCache.Cache K vs.length (C.k*C.L)}

theorem from_stripes (h : Operands A C s a p side vs ids)
    (data : Image side s t a vs.length p C.k (planes r) d ids)
    (num : StripeResult enc D t out)
    (eval : Agrees A C vs D) :
    Padding C t vs.length d (planes r) ∧
      ∀ x ∈ C.cols, ∀ i, ∀ hi : i<vs.length,
      bit (Cross.Filter.available t (out+(enc 0).val) d q (planes r)
        (C.chunk x*vs.length+i)) (C.lane x) = A.q.graph.dag.support vs[i] x := by
  constructor
  · intro j hj lane i hi e
    rw [(data _ hj _ hi).mask] at e
    exact h.padding j hj lane e
  intro x hx i hi
  have cell := data _ (C.limit x hx) _ hi
  have mem := List.getElem_mem hi
  apply WMI.GX.Net.Priority.Stage.Cell.exact (codec:=WMI.Packed.Image.codec enc) _ (h.actual _ hx)
  apply WMI.GX.Net.Priority.Stage.cell_from_stripe
    (i:=⟨i,hi⟩) (j:=⟨C.chunk x,C.limit x hx⟩) num (C.bounded _ hx)
  · rw [cell.mask]
    exact h.active _ hx _ mem
  · exact eval x hx i hi
  · intro value prices j price tag
    exact cell.prices (h.rows _ hx i hi _ _ _ _ tag _) (h.targets _ hx _ mem _ _ _ _ tag)

end WMI.Search.Gather
