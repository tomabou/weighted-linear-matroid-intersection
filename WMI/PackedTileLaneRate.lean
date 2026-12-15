import WMI.PackedTileRate

/-! Packing the orientation whose other dimension is scarce.
For a long tile the rectangle charge is divided by the lane count.
For a short tile no density or aspect assumption is needed: charge a
polynomial of the scarce dimension, which the large-aspect branch can
absorb. This is the local numerical estimate, not the traversal bill. -/
namespace WMI.Packed.Tile
noncomputable section
variable {L a s k R : ℕ} {η : ℝ}

theorem parts_upper (hL : 0<L) :
    (Rows.parts s L:ℝ) ≤ (s:ℝ)/L+1 := by
  have hi : (0:ℝ)<L := by exact_mod_cast hL
  have h := Nat.div_mul_le_self (s+L-1) L
  have hu : Rows.parts s L*L≤s+L := h.trans (Nat.sub_le _ _)
  have K : (Rows.parts s L:ℝ)*L≤(s:ℝ)+L := by exact_mod_cast hu
  calc
    (Rows.parts s L:ℝ) ≤ ((s:ℝ)+L)/L := (le_div_iff₀ hi).mpr K
    _ = (s:ℝ)/L+1 := by field_simp

theorem rectangle_swap (a s : ℕ) : rectangle a s=rectangle s a := by
  unfold rectangle cap
  rw [max_comm,min_comm]

private theorem long_face : (s:ℝ)*Real.sqrt a≤rectangle a s := by
  unfold rectangle cap
  rcases le_total a s with le | le
  · rw [max_eq_right (show (a:ℝ)≤s by exact_mod_cast le),min_eq_left le]
  · rw [max_eq_left (show (s:ℝ)≤a by exact_mod_cast le),min_eq_right le]
    have h : Real.sqrt (s:ℝ)≤Real.sqrt (a:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast le)
    calc
      (s:ℝ)*Real.sqrt a = (Real.sqrt s*Real.sqrt s)*Real.sqrt a := by rw [Real.mul_self_sqrt (by positivity)]
      _ ≤ (Real.sqrt a*Real.sqrt s)*Real.sqrt a := by gcongr
      _ = (a:ℝ)*Real.sqrt s := by
        rw [show (Real.sqrt a*Real.sqrt s)*Real.sqrt a=(Real.sqrt a*Real.sqrt a)*Real.sqrt s by ring,
          Real.mul_self_sqrt (by positivity)]

theorem one_axis (hL : 0<L) :
    rectangle a (Rows.parts s L) ≤ rectangle a s/L + ((a:ℝ)+1)*Real.sqrt a := by
  let w := Rows.parts s L
  have hu : (0:ℝ)<L := by exact_mod_cast hL
  have pos : 0≤Real.sqrt (a:ℝ) := Real.sqrt_nonneg _
  rcases le_total a w with he|he
  · have eq : rectangle a w=(w:ℝ)*Real.sqrt a := by unfold rectangle cap;rw [max_eq_right (show (a:ℝ)≤w by exact_mod_cast he),min_eq_left he]
    rw [eq]
    have h := mul_le_mul_of_nonneg_right (parts_upper (s:=s) hL) pos
    have J := div_le_div_of_nonneg_right (long_face (a:=a) (s:=s)) hu.le
    have eq' : ((s:ℝ)/L+1)*Real.sqrt a=((s:ℝ)*Real.sqrt a)/L+Real.sqrt a := by ring
    rw [eq'] at h
    nlinarith
  · have eq : rectangle a w=(a:ℝ)*Real.sqrt w := by unfold rectangle cap;rw [max_eq_left (show (w:ℝ)≤a by exact_mod_cast he),min_eq_right he]
    rw [eq]
    have E : Real.sqrt (w:ℝ)≤Real.sqrt a := Real.sqrt_le_sqrt (by exact_mod_cast he)
    have Q := mul_le_mul_of_nonneg_left E (by positivity : (0:ℝ)≤a)
    have p : 0≤rectangle a s/L := by unfold rectangle;positivity
    nlinarith

theorem lane_work (hL : 0<L) (hη : 0≤η) (hR : a≤R) :
    work a k (Rows.parts s L) η ≤ (R:ℝ)^η *
      (((a:ℝ)*s+(k:ℝ)*rectangle a s)/L + a + (k:ℝ)*(a+1)*Real.sqrt a) := by
  let w := Rows.parts s L
  have hb : 0 ≤ (a:ℝ)*w+(k:ℝ)*rectangle a w := by unfold rectangle; positivity
  have hw : ((cap a w:ℕ):ℝ)^η≤(R:ℝ)^η :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (min_le_left a w).trans hR) hη
  have HA := mul_le_mul_of_nonneg_left (parts_upper (s:=s) hL) (by positivity : (0:ℝ)≤a)
  have HR := mul_le_mul_of_nonneg_left (one_axis (a:=a) (s:=s) hL) (by positivity : (0:ℝ)≤k)
  have loc : (a:ℝ)*w+(k:ℝ)*rectangle a w≤
      (((a:ℝ)*s+(k:ℝ)*rectangle a s)/L + a +(k:ℝ)*(a+1)*Real.sqrt a) := by
    calc
      _ ≤ (a:ℝ)*((s:ℝ)/L+1)+(k:ℝ)*(rectangle a s/L+(a+1)*Real.sqrt a) := add_le_add HA HR
      _ = _ := by ring
  unfold work
  change ((a:ℝ)*w+(k:ℝ)*rectangle a w)*((cap a w:ℕ):ℝ)^η≤_
  rw [mul_comm ((R:ℝ)^η)]
  exact mul_le_mul loc hw (Real.rpow_nonneg (by positivity) η) (hb.trans loc)

end
end WMI.Packed.Tile
