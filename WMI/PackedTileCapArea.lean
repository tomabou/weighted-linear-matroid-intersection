import WMI.PackedTileLevelRate

/-! The output-area term is charged at the actual cap, not at the
ambient rank. This matters on a failing small capped traversal. -/
namespace WMI.Packed.Tile
open Finset
noncomputable section
variable {r n h : ℕ} {side : Bool}

theorem area_cap (D : WMI.Cost.Level r n h side)
    (_hr : 0<r) (hn : r≤n) (hh : 0<h) : areaOf D ≤ (if side then 2 else 1)*(n:ℝ)*h := by
  cases side
  · unfold areaOf small large
    simp only [Bool.false_eq_true,ite_false,one_mul]
    calc
      _ ≤ ∑ j∈range D.nodes, (h:ℝ)*D.cols j := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.cap j (mem_range.mp hj)) (by positivity)
      _ = (h:ℝ)*(∑ j∈range D.nodes, (D.cols j:ℝ)) := by rw [mul_sum]
      _ ≤ (n:ℝ)*h := by
        rw [mul_comm (n:ℝ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast D.colSum) (by positivity)
  · have cap : WMI.Search.normal r n h true * r ≤ 2*n*h := by
      change (n*h+r-1)/r*r ≤ _
      have H := Nat.div_mul_le_self (n*h+r-1) r
      have P := hn.trans (Nat.le_mul_of_pos_right n hh)
      rw [Nat.mul_assoc]
      omega
    unfold areaOf small large
    simp only [ite_true]
    calc
      _ ≤ ∑ j∈range D.nodes, (D.cols j:ℝ)*WMI.Search.normal r n h true := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast D.cap j (mem_range.mp hj)) (by positivity)
      _ = (∑ j∈range D.nodes, (D.cols j:ℝ))*WMI.Search.normal r n h true := by rw [sum_mul]
      _ ≤ (r:ℝ)*WMI.Search.normal r n h true := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.colSum) (by positivity)
      _ ≤ _ := by rw [mul_comm (r:ℝ)]; exact_mod_cast cap

theorem area_sqrt (D : WMI.Cost.Level r n h side)
    (hr : 0<r) (hn : r≤n) (hh : 0<h) (le : h≤r) :
    areaOf D ≤ 2*(n:ℝ)*Real.sqrt r*Real.sqrt h := by
  refine (area_cap D hr hn hh).trans ?_
  have H : (h:ℝ) ≤ Real.sqrt r*Real.sqrt h := by
    calc
      (h:ℝ) = Real.sqrt (h:ℝ)*Real.sqrt h := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show (h:ℝ)≤r by exact_mod_cast le)) (Real.sqrt_nonneg _)
  cases side <;> simp only [ite_true,Bool.false_eq_true,ite_false,one_mul] <;>
    nlinarith only [mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ)≤n),
      show (0:ℝ)≤n * Real.sqrt r * Real.sqrt h by positivity]


/-- One trial layer has the same asymptotic envelope in the scalar and
genuinely packed regimes. All additive tile edges are charged here. -/
theorem capped_envelope (D : WMI.Cost.Level r n h side)
    (hr : 0<r) (hn : r≤n) (hh : 0<h) (le : h≤r) {L k : ℕ} {η : ℝ}
    (hη : 0≤η) (lanes : 0<L) (laneCap : (L:ℝ)≤4*Real.sqrt r)
    (innerCap : (k:ℝ)≤2*Real.sqrt r) (aspect : L=1 ∨ r*r≤n) :
    (∑ j∈range D.nodes, work (small D j) k (WMI.Packed.Rows.parts (large D j) L) η) ≤
      (r:ℝ)^η * (28*(n:ℝ)*Real.sqrt r*Real.sqrt h/L) := by
  have area := area_sqrt D hr hn hh le
  have M : D.mass ≤ 3*(n:ℝ)*Real.sqrt h := by
    cases side
    · exact (D.left hh hn).trans (by nlinarith [show (0:ℝ)≤n*Real.sqrt h by positivity])
    · exact D.right hr hh hn
  have H := mul_le_mul_of_nonneg_right innerCap (show (0:ℝ)≤(n:ℝ)*Real.sqrt h by positivity)
  have hL : (0:ℝ)<L := by exact_mod_cast lanes
  rcases aspect with rfl|packed
  · apply (scalar_level D hη).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have P := mul_le_mul_of_nonneg_left M (show (0:ℝ)≤k by positivity)
    rw [Nat.cast_one,div_one]
    nlinarith only [area,H,P,show (0:ℝ)≤n * Real.sqrt r * Real.sqrt h by positivity]
  · have P := packed_middle (d:=k) D hr hh hn lanes hη packed (C:=4) (by norm_num) laneCap
    apply P.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (le_div_iff₀ hL).mpr
    rw [add_mul,div_mul_cancel₀ _ hL.ne']
    have h₁ : (1:ℝ)≤Real.sqrt h := Real.one_le_sqrt.mpr (by exact_mod_cast hh)
    have K := mul_le_mul_of_nonneg_left laneCap (show (0:ℝ)≤n by positivity)
    have O := le_mul_of_one_le_right (show (0:ℝ)≤(n:ℝ)*Real.sqrt r by positivity) h₁
    nlinarith only [area,H,K,O]

end
end WMI.Packed.Tile
