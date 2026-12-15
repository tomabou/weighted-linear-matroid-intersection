import WMI.SearchPriceOverheadBase
import WMI.SearchTallClock
import WMI.SearchNumericResources
import WMI.SearchFilterCut

/-! A Word-RAM clock for work outside multiplication and outside the
existing per-packet tape charge. The filter's lane-enumeration cost is
explicit in both word length and its dyadic search stride. -/
namespace WMI.Search.Build.CrossingBill
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock WMI.StepTranspose
open WMI.Search WMI.Search.Cross WMI.Search.Gather WMI.Search.Nested.Dispatch
open Finset
noncomputable section

def numerical (side : Bool) (q a k y H : ℕ) : ℕ :=
  if side then Tall.overhead q a k y H (Rows.parts y (2^H))+129
  else Numeric.overhead false q a k (Rows.parts y (2^H))+129

def otherCost (b d p a w : ℕ) : ℕ :=
  51+(46+w*(a*(11*p+12)+9))+Cross.Filter.cost b d a w p+(7*(a*w)+15*(w*b))

def fee (side : Bool) (q b d p a k y H : ℕ) : ℕ :=
  numerical side q a k y H + otherCost b d p a (Rows.parts y (2^H))

def numericalConstant (q : ℕ) := 500+200*q+24*q*q
def filterConstant (p : ℕ) := 150+21*p

theorem partial_le (b d p a w : ℕ) :
    (otherCost b d p a w:ℝ) ≤ (filterConstant p:ℝ)*basic a w + (Cross.rate d+15:ℕ)*b*w := by
  have F : otherCost b d p a w≤filterConstant p*(1+a+w+a*w)+(Cross.rate d+15)*b*w := by
    unfold otherCost filterConstant Cross.Filter.cost Cross.cycles
    ring_nf
    omega
  unfold basic
  exact_mod_cast F

theorem left_bound (q a k y H : ℕ) :
    (numerical false q a k y H:ℝ) ≤ (numericalConstant q:ℝ)*leftArea a k (Rows.parts y (2^H)) := by
  let w := Rows.parts y (2^H)
  have F : numerical false q a k y H≤numericalConstant q*(1+a+k+w+a*k+a*w+k*w) := by
    change compactOverhead q a k w+129≤_
    unfold numericalConstant compactOverhead compactTicks Slice.maskedCost
      Slice.gatherCost Slice.rowCost TailRows.ticks stripeCost IndexCopy.rectCost
      IndexCopy.lineCost PlaneRect.rectCost PlaneRect.lineCost
    ring_nf
    omega
  unfold leftArea
  exact_mod_cast F

theorem right_bound (q a k y H : ℕ) :
    (numerical true q a k y H:ℝ)≤(numericalConstant q:ℝ)*rightArea a k y H := by
  have area (a y H : ℕ) :
      (Tall.area a y H:ℝ)≤(a:ℝ)*y/(2:ℝ)^H+a+y+(2:ℝ)^H := by
    have z : ((a*y)/(2^H):ℕ)*(2^H)≤a*y := Nat.div_mul_le_self _ _
    have z' : (((a*y)/(2^H):ℕ):ℝ)*(2:ℝ)^H≤(a:ℝ)*y := by exact_mod_cast z
    have p := (le_div_iff₀ (by positivity : 0<(2:ℝ)^H)).mpr z'
    unfold Tall.area
    push_cast
    linarith only [p]
  have h₁ : ((470+170*q+12*q*q:ℕ):ℝ)≤(numericalConstant q:ℝ) := by
    have a : 470+170*q+12*q*q≤numericalConstant q := by
      unfold numericalConstant
      ring_nf
      omega
    exact_mod_cast a
  unfold rightArea
  have h₂ : (numerical true q a k y H:ℝ) ≤
      ((470+170*q+12*q*q:ℕ):ℝ)*(((Tall.area a y H:ℝ)+(Tall.area a k H:ℝ))*(H+1)+y*k) := by
    exact_mod_cast Tall.total_bound q a k y H
  refine h₂.trans ?_
  apply mul_le_mul h₁
  · have X := mul_le_mul_of_nonneg_right (add_le_add (area a y H) (area a k H)) (by positivity : 0≤(H:ℝ)+1)
    linarith only [X]
  · positivity
  · positivity

theorem left_fee (q b d p a k y H : ℕ) :
    (fee false q b d p a k y H:ℝ) ≤
      (numericalConstant q:ℝ)*leftArea a k (Rows.parts y (2^H))+
      (filterConstant p:ℝ)*basic a (Rows.parts y (2^H))+
      (Cross.rate d+15:ℕ)*b*(Rows.parts y (2^H)) := by
  have F := add_le_add (left_bound q a k y H) (partial_le b d p a (Rows.parts y (2^H)))
  unfold fee
  push_cast at F ⊢
  simpa only [add_assoc] using F

theorem right_fee (q b d p a k y H : ℕ) :
    (fee true q b d p a k y H:ℝ) ≤
      (numericalConstant q:ℝ)*rightArea a k y H+
      (filterConstant p:ℝ)*basic a (Rows.parts y (2^H))+
      (Cross.rate d+15:ℕ)*b*(Rows.parts y (2^H)) := by
  have F := add_le_add (right_bound q a k y H) (partial_le b d p a (Rows.parts y (2^H)))
  unfold fee
  push_cast at F ⊢
  simpa only [add_assoc] using F


end
end WMI.Search.Build.CrossingBill
