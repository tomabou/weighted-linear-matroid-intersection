import WMI.GXBulk
import WMI.GXSelectorCost

/-!
# Paying for the fixed threshold program

The ideal activation bill already reserves an entire scalar mate
operation per entry. Its constant multiple covers descriptor loads,
threshold/serial broadcasts and both activation and outer controls.
The aggregate bound includes the bootstrap and restoration wrapper.
-/
namespace WMI.GX.Net.Physical.Book.Dispatch
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Desc Lane Lane.Stream

variable {E K : Type} {r b Δ : ℕ} {g : Book E K r b} {s t : State b}
variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r}

omit [Field K] [DecidableEq E] in
theorem setup_bill (g : Book E K r b) (hits : ℕ) :
    10*planes r+4+2*21 ≤ Select.ticks g.labels.length r b hits := by
  unfold Select.ticks
  by_cases h : packets r b = 0
  · have h₀ := (covers r b g.space.positive).1
    rw [h,Nat.zero_mul] at h₀
    have hw : planes r = 4 := by rw [Nat.eq_zero_of_le_zero h₀];rfl
    omega
  · have h₁ := Nat.le_mul_of_pos_right (11*planes r+26)
      (show 0 < 2*(packets r b+packets g.labels.length b) by omega)
    omega

theorem charge_bill (g : Book E K r b) (q : c.At) (vs : List (V E r)) :
    charge g q vs + 21 ≤
      4*(pickerBill g.labels.length r b vs.length + maskedCharge q vs g.labels.length b) := by
  have h₁ := setup_bill g vs.length
  have h₂ := Nat.mul_le_mul_right vs.length
    (show 73+25*planes r ≤ 4*(25*planes r+20) by omega)
  rw [Nat.mul_assoc 4] at h₂
  unfold charge scanCost budget pickerBill
  omega

theorem split_charge (q : c.At) (vs us : List (V E r)) (n b : ℕ) :
    maskedCharge q (vs ++ us) n b = maskedCharge q vs n b + maskedCharge q us n b := by
  simp only [maskedCharge,leftCalls,rightCalls,List.filter_append,List.length_append]
  ring

theorem bulk_bound (g : Book E K r b) (q : c.At) (ws : List (List (V E r))) :
    (ws.map (charge g q)).sum + 21*ws.length ≤ 4*invoice q g ws := by
  induction ws with
  | nil => simp [invoice,maskedCharge,leftCalls,rightCalls]
  | cons vs ws ih =>
    have h := charge_bill g q vs
    unfold invoice at *
    dsimp only at ih
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_cons,split_charge]
    omega

variable [DecidableEq K]

def reservation (g : Book E K r b) (q : c.At) (X Y : Labels E r) :=
  let ws := (shortWaves q X Y g.labels).1
  (Rate.withMate r b).total g.labels.length r b ws.length ws.flatten.length +
    maskedCharge q ws.flatten g.labels.length b

theorem bound (g : Book E K r b) (hp : Prices c q X Y Δ) :
    let ws := (physicalWaves q X Y g.left g.right g.labels).1
    (ws.map (charge g q)).sum + 21 ≤ 40*reservation g q X Y := by
  intro ws
  have hl : 1 ≤ ws.length := by
    have eq : 5*(5*r+1)+4*r = (29*r+4)+1 := by omega
    have ht : (⟨0,Net.initial q,∅⟩ : Wave.Mark (V E r)).time < 5*r+1 :=
      Nat.succ_pos _
    unfold ws physicalWaves Wave.search
    rw [eq,Wave.flow,ite_eq_left ht]
    exact Nat.succ_pos _
  have h₁ := bulk_bound g q ws
  have h₂ : invoice q g ws ≤ 10*reservation g q X Y := reserves hp g
  omega

theorem clocked [Fintype E] (net : Network g q X Y Δ) (h : Prepared g q X Y s) :
    ∃ k t, Exec packed s k t ∧ k ≤ 40*reservation g q X Y ∧ Result g q X Y s t := by
  obtain ⟨k,t,e,hk,out⟩ := solve net h
  exact ⟨k,t,e,hk.trans (bound _ net.prices),out⟩

end WMI.GX.Net.Physical.Book.Dispatch
