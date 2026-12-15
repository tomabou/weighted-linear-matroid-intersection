import WMI.CostSearch

/-! Pricing failures with their own trial caps, not with the final cap
again. The geometric factor is constant even on a failed last trial. -/
namespace WMI.Cost.Entry
open WMI.Search Finset
noncomputable section
variable {r n : ℕ}

theorem price_retries (e : WMI.Cost.Entry) (hr : 0<r)
    (left : quantity false e.tape≤r) (right : quantity true e.tape≤n)
    {factor : ℝ} (pos : 0≤factor) (fee : ℕ → ℝ)
    (bill : ∀ i, fee i≤factor*Real.sqrt (trialCap r i)) :
    ∃ t, t+1≤r.log2+2 ∧ e.accepted r n=trialCap r t ∧
      (∑ i∈range (t+1), fee i)≤5*factor*Real.sqrt (e.accepted r n) := by
  obtain ⟨_,_,t,H,J,cap⟩ := e.result hr left right
  refine ⟨t,H,J,?_⟩
  calc
    _ ≤ ∑ i∈range (t+1), factor*Real.sqrt (trialCap r i) := sum_le_sum (fun i _ => bill i)
    _ = factor*(∑ i∈range (t+1), Real.sqrt (trialCap r i)) := by rw [mul_sum]
    _ ≤ factor*(5*Real.sqrt (e.accepted r n)) := mul_le_mul_of_nonneg_left cap pos
    _ = _ := by ring

end
end WMI.Cost.Entry
