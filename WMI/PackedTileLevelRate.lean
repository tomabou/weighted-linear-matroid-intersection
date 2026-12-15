import WMI.PackedTileLaneRate
import WMI.CostSearch

/-! The word-packed rectangular bill on a real split level. The large
dimension is packed (targets on the left, sources on the right).
The small dimension is at most the rank and its total over the
disjoint level is at most the rank. -/
namespace WMI.Packed.Tile
open Finset
noncomputable section
variable {r n h d L : ℕ} {η : ℝ} {side : Bool}

def small (D : WMI.Cost.Level r n h side) (j : ℕ) :=
  if side then D.cols j else D.rows j
def large (D : WMI.Cost.Level r n h side) (j : ℕ) :=
  if side then D.rows j else D.cols j

theorem small_sum (D : WMI.Cost.Level r n h side) :
    ∑ j∈range D.nodes, small D j ≤ r := by
  cases side
  · simpa [small] using D.rowSum
  · simpa [small] using D.colSum

theorem large_sum (D : WMI.Cost.Level r n h side) :
    ∑ j∈range D.nodes, large D j ≤ n := by
  cases side
  · simpa [large] using D.colSum
  · simpa [large] using D.rowSum

private theorem small_range (D : WMI.Cost.Level r n h side) {j : ℕ} (hj : j∈range D.nodes) :
    small D j≤r :=
  (single_le_sum (f:=small D) (fun _ _ => Nat.zero_le _) hj).trans (small_sum D)

private theorem large_range (D : WMI.Cost.Level r n h side) {j : ℕ} (hj : j∈range D.nodes) :
    large D j≤n :=
  (single_le_sum (f:=large D) (fun _ _ => Nat.zero_le _) hj).trans (large_sum D)

private theorem eqMass (D : WMI.Cost.Level r n h side) :
    (∑ j∈range D.nodes, rectangle (small D j) (large D j))=D.mass := by
  unfold WMI.Cost.Level.mass
  apply sum_congr rfl
  intro j _
  unfold small large
  cases side
  · simp [rectangle,cap,WMI.Cost.rectangle,Nat.cast_min]
  · simpa only [ite_true,rectangle_swap,rectangle,cap,WMI.Cost.rectangle,Nat.cast_min] using
      (show rectangle (D.cols j) (D.rows j)=rectangle (D.rows j) (D.cols j) from rectangle_swap _ _)

private theorem small_sqrt {a : ℕ} (h : a≤r) :
    ((a:ℝ)+1)*Real.sqrt a≤2*a*Real.sqrt r := by
  rcases Nat.eq_zero_or_pos a with hz|pos
  · simp [hz]
  · have H : (a:ℝ)+1≤2*a := by
      have h' : (1:ℝ)≤a := by exact_mod_cast pos
      linarith
    have R : Real.sqrt (a:ℝ)≤Real.sqrt r := Real.sqrt_le_sqrt (by exact_mod_cast h)
    exact mul_le_mul H R (by positivity) (by positivity)

def areaOf (D : WMI.Cost.Level r n h side) : ℝ :=
  ∑ j∈range D.nodes, (small D j:ℝ)*large D j

theorem area_bound (D : WMI.Cost.Level r n h side) :
    areaOf D ≤ (r:ℝ)*n := by
  unfold areaOf
  calc
    _ ≤ ∑ j∈range D.nodes, (small D j:ℝ)*n :=
      sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (by exact_mod_cast large_range D hj) (by positivity))
    _ = (∑ j∈range D.nodes, (small D j:ℝ))*n := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast small_sum D) (by positivity)

theorem packed_level_exact (D : WMI.Cost.Level r n h side)
    (rPos : 0<r) (hPos : 0<h) (rank : r≤n) (lanes : 0<L) (hη : 0≤η) :
    (∑ j∈range D.nodes, work (small D j) d (Rows.parts (large D j) L) η) ≤
      (r:ℝ)^η * ((areaOf D+3*(d:ℝ)*n*Real.sqrt h)/L + r + 2*(d:ℝ)*r*Real.sqrt r) := by
  have lane' : 0≤(L:ℝ) := by positivity
  have sR : (∑ j∈range D.nodes, (small D j:ℝ))≤r := by exact_mod_cast small_sum D
  have mass : (∑ j∈range D.nodes, rectangle (small D j) (large D j))≤3*(n:ℝ)*Real.sqrt h := by
    rw [eqMass]
    cases side
    · exact (D.left hPos rank).trans (by nlinarith [show 0≤(n:ℝ)*Real.sqrt h by positivity])
    · exact D.right rPos hPos rank
  have extras : (∑ j∈range D.nodes, ((small D j:ℝ)+1)*Real.sqrt (small D j))≤2*(r:ℝ)*Real.sqrt r := by
    calc
      _ ≤ ∑ j∈range D.nodes, 2*(small D j:ℝ)*Real.sqrt r :=
        sum_le_sum (fun j hj => small_sqrt (small_range D hj))
      _ = 2*(∑ j∈range D.nodes, (small D j:ℝ))*Real.sqrt r := by rw [←sum_mul, ←mul_sum]
      _ ≤ _ := by gcongr
  have C := sum_le_sum (s:=range D.nodes)
    (fun j hj => lane_work (L:=L) (a:=small D j) (s:=large D j) (k:=d) lanes hη (small_range D hj))
  refine C.trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_add_distrib,sum_add_distrib,←sum_div,sum_add_distrib,←mul_sum]
  have line := div_le_div_of_nonneg_right
    (add_le_add (by rfl : (∑ j∈range D.nodes, (small D j:ℝ)*large D j)≤areaOf D) (mul_le_mul_of_nonneg_left mass (by positivity : (0:ℝ)≤d))) lane'
  have endB := mul_le_mul_of_nonneg_left extras (by positivity : (0:ℝ)≤d)
  calc
    _ = (∑ j∈range D.nodes, (small D j:ℝ)*large D j +
        (d:ℝ)*(∑ j∈range D.nodes, rectangle (small D j) (large D j)))/L +
        (∑ j∈range D.nodes, (small D j:ℝ)) +
        (d:ℝ)*(∑ j∈range D.nodes, ((small D j:ℝ)+1)*Real.sqrt (small D j)) := by
      congr 1; simp [mul_assoc,Finset.mul_sum]
    _ ≤ _ := by
      rw [show (d:ℝ)*(3*n*Real.sqrt h)=3*d*n*Real.sqrt h by ring] at line
      rw [show (d:ℝ)*(2*r*Real.sqrt r)=2*d*r*Real.sqrt r by ring] at endB
      exact add_le_add (add_le_add line sR) endB

theorem packed_level (D : WMI.Cost.Level r n h side)
    (rPos : 0<r) (hPos : 0<h) (rank : r≤n) (lanes : 0<L) (hη : 0≤η) :
    (∑ j∈range D.nodes, work (small D j) d (Rows.parts (large D j) L) η) ≤
      (r:ℝ)^η * (((r:ℝ)*n+3*(d:ℝ)*n*Real.sqrt h)/L + r + 2*(d:ℝ)*r*Real.sqrt r) := by
  apply (packed_level_exact D rPos hPos rank lanes hη).trans
  gcongr
  exact area_bound D

theorem scalar_level (D : WMI.Cost.Level r n h side) (hη : 0≤η) :
    (∑ j∈range D.nodes, work (small D j) d (Rows.parts (large D j) 1) η) ≤
      (r:ℝ)^η * (areaOf D + d*D.mass) := by
  have f (j : ℕ) (hj : j∈range D.nodes) :
      work (small D j) d (Rows.parts (large D j) 1) η ≤ (r:ℝ)^η *
        ((small D j:ℝ)*large D j+d*rectangle (small D j) (large D j)) := by
    unfold work
    rw [show Rows.parts (large D j) 1=large D j by simp [Rows.parts],
      mul_comm ((r:ℝ)^η)]
    apply mul_le_mul_of_nonneg_left _ (by unfold rectangle;positivity)
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (min_le_left _ _).trans (small_range D hj)) hη
  refine (sum_le_sum f).trans ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,eqMass]
  exact le_rfl


/-- In the genuinely packed aspect regime, only the area-sensitive
product and the cap term need division by the lane count. The short
dimension has rank-squared total correction, small enough to absorb
in the large input without requiring densely selected rows. -/
theorem packed_middle (D : WMI.Cost.Level r n h side)
    (rPos : 0<r) (hPos : 0<h) (rank : r≤n) (lanes : 0<L) (hη : 0≤η)
    (middle : r*r≤n) {C : ℝ} (Cpos : 0≤C) (laneRate : (L:ℝ)≤C*Real.sqrt r) :
    (∑ j∈range D.nodes, work (small D j) d (Rows.parts (large D j) L) η) ≤
      (r:ℝ)^η * ((areaOf D+(3+2*C)*(d:ℝ)*n*Real.sqrt h)/L+n) := by
  apply (packed_level_exact D rPos hPos rank lanes hη).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have lpos : (0:ℝ)<L := by exact_mod_cast lanes
  have square : (r:ℝ)*(r:ℝ)≤n := by exact_mod_cast middle
  have hr : (0:ℝ)≤r := by positivity
  have hOne : (1:ℝ)≤Real.sqrt h := Real.one_le_sqrt.mpr (by exact_mod_cast hPos)
  have p : (2*(d:ℝ)*r*Real.sqrt r)*L ≤ 2*C*(d:ℝ)*n*Real.sqrt h := by
    calc
      _ ≤ (2*(d:ℝ)*r*Real.sqrt r)*(C*Real.sqrt r) :=
        mul_le_mul_of_nonneg_left laneRate (by positivity)
      _ = 2*C*d*((r:ℝ)*r) := by
        rw [show 2*(d:ℝ)*r*Real.sqrt r*(C*Real.sqrt r)=
          2*C*d*r*(Real.sqrt r*Real.sqrt r) by ring,Real.mul_self_sqrt hr]
        ring
      _ ≤ 2*C*d*n := mul_le_mul_of_nonneg_left square (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hOne
  have P := (le_div_iff₀ lpos).mpr p
  have E : (areaOf D+(3+2*C)*(d:ℝ)*n*Real.sqrt h)/L =
      (areaOf D+3*(d:ℝ)*n*Real.sqrt h)/L + (2*C*(d:ℝ)*n*Real.sqrt h)/L := by ring
  rw [E]
  linarith [show (r:ℝ)≤n by exact_mod_cast rank]

end
end WMI.Packed.Tile
