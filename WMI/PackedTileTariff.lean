import WMI.PackedDispatch

/-! # Billing thin tiled multiplication on the actual packet dimensions
The rows×packets area here is physical; it is not divided by an
additional lane count. Tiles use an inner capacity floor(sqrt u). -/
namespace WMI.Packed.Tile
open WMI.Packed
variable {p k w u a d c : ℕ}

def cap (p w : ℕ) := min p w
def depth (u : ℕ) := u.sqrt

def count (p k w : ℕ) :=
  let u := cap p w
  Rows.parts p u * Rows.parts k (depth u) * Rows.parts w u

theorem thin (hu : 0<u) (ha : a≤u) (hd : d≤depth u) (hc : c≤u) :
    a≤u ∧ d≤Nat.sqrt (u-1)+1 ∧ c≤u := by
  refine ⟨ha,hd.trans ?_,hc⟩
  unfold depth
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt'.mpr
  have V := Nat.lt_succ_sqrt' (u-1)
  rw [Nat.succ_eq_add_one] at V
  have h : u≤((u-1).sqrt+1)^2 := by omega
  exact h.trans_lt (Nat.pow_lt_pow_left (by omega) (by decide))

theorem capacity_pos (hp : 0<p) (hw : 0<w) :
    0<cap p w ∧ 0<depth (cap p w) := by
  have h := lt_min hp hw
  refine ⟨h,?_⟩
  exact Nat.sqrt_pos.mpr h

theorem rounding (x y : ℕ) (_hy : 0<y) :
    Rows.parts x y*y≤x+y-1 := by
  exact Nat.div_mul_le_self _ _

theorem parts_same (x : ℕ) (hx : 0<x) : Rows.parts x x = 1 := by
  unfold Rows.parts
  have le : x*1≤x+x-1 := by omega
  have lt : x+x-1<x*2 := by omega
  exact Nat.le_antisymm (by have := (Nat.div_lt_iff_lt_mul hx).mpr (by simpa [Nat.mul_comm] using lt);omega)
    ((Nat.le_div_iff_mul_le hx).mpr (by simpa [Nat.mul_comm] using le))

theorem outer_bill (hp : 0<p) (hw : 0<w) :
    Rows.parts p (cap p w)*Rows.parts w (cap p w)*(cap p w)^2 ≤ 2*p*w := by
  rcases le_total p w with le | le
  · rw [cap,min_eq_left le,parts_same p hp,Nat.one_mul,pow_two]
    have h : Rows.parts w p*p ≤ 2*w := by have := rounding w p hp;omega
    rw [←Nat.mul_assoc,Nat.mul_right_comm 2 p w]
    exact Nat.mul_le_mul_right _ h
  · rw [cap,min_eq_right le,parts_same w hw,Nat.mul_one,pow_two,←Nat.mul_assoc]
    have h : Rows.parts p w*w ≤ 2*p := by have := rounding p w hw;omega
    exact Nat.mul_le_mul_right _ h

/-- The exact integer tariff of the tile schedule. Multiplying by the
inner capacity avoids any rounding assumptions in the right-hand side. -/
theorem count_bill (hp : 0<p) (hw : 0<w) :
    count p k w*(cap p w)^2*depth (cap p w) ≤
      2*p*w*(k+depth (cap p w)) := by
  have H := outer_bill hp hw
  have G := rounding k (depth (cap p w)) (capacity_pos hp hw).2
  unfold count
  calc
    _ = (Rows.parts p (cap p w)*Rows.parts w (cap p w)*(cap p w)^2)*
        (Rows.parts k (depth (cap p w))*depth (cap p w)) := by ring
    _ ≤ _ := Nat.mul_le_mul H (G.trans (Nat.sub_le _ _))

theorem depth_square (hu : 0<u) : u < 4*(depth u)^2 := by
  have h := Nat.lt_succ_sqrt' u
  have pos : 0<depth u := Nat.sqrt_pos.mpr hu
  unfold depth at *
  by_cases e : u.sqrt=1
  · simpa [e] using h
  · nlinarith

end WMI.Packed.Tile
