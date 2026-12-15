import WMI.PivotCrossStripe
import WMI.SearchFilterStage

/-! # The weighted filter reads the actual corrected zero plane -/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cross WMI.RAM WMI.Packed WMI.Packed.Walk WMI.GX.Bits WMI.GX.Net.Lane
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Stage c F₀ F₁} {b q rows p L out prices : ℕ} {s : State b}
variable {enc : K ≃ Fin q} {D : WMI.PivotCache.Cache K rows (p*L)}
variable {v w : Node} {i : Fin rows} {j : Fin p} {lane : Fin b}

/-- Only signed prices and eligibility are separate inputs. In contrast
to a supplied field table, the numerical part is taken directly from the
proved corrected crossing output. -/
theorem cell_from_stripe
    (H : WMI.PivotCache.CrossBlock.StripeResult enc D s out) (hl : lane.val<L)
    (active : bit (s.mem (word b prices)) lane=true ↔ ∃ x py a y, A.pairData v w x py a y)
    (agreement : ∀ x py a y, A.pairData v w x py a y →
      D.eval i ⟨j.val*L+lane.val,Address.digit_lt j.isLt hl⟩=x)
    (costs : ∀ x py a y, A.pairData v w x py a y → Filter.Prices s prices lane py a y) :
    Cell A (Image.codec enc) s (out+(enc 0).val+(j.val*rows+i.val)*q) prices lane v w := by
  refine ⟨active,?_⟩
  intro x py a y h
  refine ⟨⟨word b (out+(j.val*rows+i.val)*q),?_,?_⟩,costs x py a y h⟩
  · change Bin.eval .add (word b (out+(j.val*rows+i.val)*q)) (word b (enc 0).val)=_
    rw [wAdd]
    congr 1
    omega
  · rw [← agreement x py a y h]
    exact H i j lane hl

end WMI.GX.Net.Priority.Stage

