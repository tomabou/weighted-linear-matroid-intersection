import WMI.SearchPriceRowMeter
import WMI.SearchTreePanels

/-! The real cap-qualified crossing rows, summed over a complete depth
of the physical search grid, fit the original source inventory. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Nested.Dispatch WMI.Search.Recursive
variable {b : ℕ} {V : Seen} {f g : Frozen} {i : Bool}
variable {L M H : ℕ} {rank : Node → ℕ}

def band (V : Seen) (i : Bool) (rank : Node → ℕ) (L H : ℕ) :=
  V.filter (fun v => sourceSide i v && decide (L≤rank v ∧ rank v<H))

theorem band_split (m₁ : L≤M) (m₂ : M≤H) :
    (band V i rank L M).length+(band V i rank M H).length=(band V i rank L H).length := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    by_cases sl : sourceSide i v = true
    · by_cases c₁ : L≤rank v <;> by_cases c₂ : M≤rank v <;> by_cases c₃ : rank v<H
      all_goals simp [band,List.filter_cons,sl,c₁,c₂,c₃] at ih ⊢
      all_goals try have h₁ : rank v<M := by omega
      all_goals try have h₂ : ¬rank v<M := by omega
      all_goals simp_all <;> omega
    · have F : sourceSide i v = false := Bool.eq_false_of_not_eq_true sl
      simp [band,F] at ih ⊢
      exact ih

theorem band_right (m : L≤M) : (band V i rank M H).length≤(band V i rank L H).length := by
  apply filter_length_mono
  intro v hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv ⊢
  exact ⟨hv.1,m.trans hv.2.1,hv.2.2⟩

theorem rows_level (G : Grid b) (mono : Monotone G.cut) (closed : Closed g V)
    (t j p d U : ℕ) (xs : List Token) (caps : Budget) (cut : f.cut=G.cut j)
    (pass : Track g f V (G.cut (j+2^t)) t U xs) :
    ((callsAt caps (plan G t j p) f xs d).map (Call.rows i)).sum ≤
      (band V i g.rank (G.cut j) (G.cut (j+2^t))).length := by
  induction t generalizing j p d f xs with
  | zero => simp [plan,callsAt]
  | succ t ih =>
    have mids : j+2^t ≤ j+2^(t+1) := by rw [Nat.pow_succ];omega
    have low : G.cut j≤G.cut (j+2^t) := mono (Nat.le_add_right _ _)
    have hi : G.cut (j+2^t)≤G.cut (j+2^(t+1)) := mono mids
    cases d with
    | zero =>
      simp only [plan,callsAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      have clock := interval_quotas (f:=Nested.high f (G.cut (j+2^t))) (i:=i)
        (top:=G.cut (j+2^(t+1))) (pass.base.closed closed) xs pass.nodes
        (fun x hx => by
          have H := pass.limit x hx
          cases x <;> exact H) caps
      have eq : onInterval (Nested.high f (G.cut (j+2^t))) (G.cut (j+2^(t+1))) i V =
          band V i g.rank (G.cut (j+2^t)) (G.cut (j+2^(t+1))) := by
        unfold onInterval band
        simp only [Nested.high,pass.base.rank]
      rw [eq] at clock
      exact clock.trans (band_right low)
    | succ d =>
      have up := pass.upper (k:=G.cut (j+2^t)) (cut.symm ▸ low)
      have dn := pass.lower closed (G.cut (j+2^t)) caps
      have eqj : j+2^t+2^t=j+2^(t+1) := by rw [Nat.pow_succ];omega
      have u := ih (f:=Nested.high f (G.cut (j+2^t))) (j+2^t) (p+G.step) d
        (Nested.calls (Nested.high f (G.cut (j+2^t))) xs) rfl (by rw [eqj];exact up)
      have l := ih (f:=f) j (p+delta G t+G.step+G.step+G.step) d _ cut dn
      simp only [plan,callsAt,List.map_append,List.sum_append]
      have part := band_split (V:=V) (i:=i) (rank:=g.rank) low hi
      rw [eqj] at u
      unfold insertions outHigh at l
      omega

end WMI.Search.Build
