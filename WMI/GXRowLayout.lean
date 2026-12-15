import WMI.GXRowLoop

/-!
# Concrete uniform storage for packet relaxation

An arena consists of six arrays of (k+1) packets, followed by k mask
words. The extra packet keeps the post-loop pointers valid. Fixed
operands (threshold, one serial, scratch) use just their first packet.
One contiguous-fit bound implies every local and cross-packet frame.
-/
namespace WMI.GX.Net.Lane.Stream
open WMI.GX.Bits WMI.RAM

variable {b base w k i j : ℕ} {side : Bool} {u v : Reg}

def span (k w : ℕ) := (k+1)*w
def endAddr (base k w : ℕ) := base + 6*span k w + k

def stride (side : Bool) (u : Reg) (w : ℕ) :=
  if u=103 ∨ (u=100 ∧ side) ∨ (u=102 ∧ ¬side) then w else 0

def ptr (side : Bool) (base k w i : ℕ) (u : Reg) :=
  base + (u.val-100)*span k w + i*stride side u w

theorem room (hi : i ≤ k) (side : Bool) (w : ℕ) (u : Reg) :
    i*stride side u w + w ≤ span k w := by
  have h : stride side u w ≤ w := by unfold stride;split <;> omega
  unfold span
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul hi h) _

theorem offset (hi : i ≤ k) (w base : ℕ) (side : Bool) (hu : u.val ≤ 105) :
    ptr side base k w i u + w ≤ base + 6*span k w := by
  have ha := room hi side w u
  have hb := Nat.mul_le_mul_right (span k w) (show u.val-100 ≤ 5 by omega)
  unfold ptr
  omega

theorem ordered (side : Bool) (base w j : ℕ)
    (hi : i ≤ k) (hu : 100 ≤ u.val) (hv : u.val < v.val) :
    ptr side base k w i u + w ≤ ptr side base k w j v := by
  have ha := room hi side w u
  have hb := Nat.mul_le_mul_right (span k w) (show u.val-100+1 ≤ v.val-100 by omega)
  rw [Nat.succ_mul] at hb
  unfold ptr
  omega

theorem apart (side : Bool) (base w : ℕ)
    (hi : i ≤ k) (hj : j ≤ k) (hu : Port u) (hv : Port v) (hne : u ≠ v) :
    ptr side base k w i u + w ≤ ptr side base k w j v ∨
    ptr side base k w j v + w ≤ ptr side base k w i u := by
  rcases lt_or_gt_of_ne (show u.val ≠ v.val from mt Fin.ext hne) with h|h
  · exact .inl (ordered _ _ _ _ hi hu.1 h)
  · exact .inr (ordered _ _ _ _ hj hv.1 h)

theorem step_ptr (side : Bool) (base k w i : ℕ) (u : Reg) :
    ptr side base k w (i+1) u = ptr side base k w i u + stride side u w := by
  simp [ptr,Nat.succ_mul,Nat.add_assoc]

theorem localize (side : Bool) (base k w i : ℕ) :
    ptr side base k w (i+1) 100 = ptr side base k w i 100 + stride side 100 w ∧
    ptr side base k w (i+1) 102 = ptr side base k w i 102 + stride side 102 w ∧
    ptr side base k w (i+1) 103 = ptr side base k w i 103 + w ∧
    ptr side base k w (i+1) 101 = ptr side base k w i 101 ∧
    ptr side base k w (i+1) 104 = ptr side base k w i 104 ∧
    ptr side base k w (i+1) 105 = ptr side base k w i 105 := by
  cases side <;> simp [step_ptr,stride]

theorem across (side : Bool) (base : ℕ) (hi : i < k) (hj : j < k)
    (hne : i ≠ j) (hu : 100 ≤ u.val) (hu' : u.val ≤ 103) {d : ℕ} (hd : d < w) :
    Outside (ptr side base k w i) w (ptr side base k w j u+d) := by
  intro v hv hv'
  by_cases h : u=v
  · subst v
    have he : u = 103 := Fin.ext (show u.val = 103 by omega)
    subst u
    have hs : stride side 103 w = w := by simp [stride]
    unfold ptr
    rw [hs]
    rcases lt_or_gt_of_ne hne with h|h
    · have h₁ := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at h₁
      omega
    · have h₁ := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at h₁
      omega
  · have h₁ := apart side base w hj.le hi.le (u:=u) (v:=v) ⟨hu,by omega⟩ ⟨by omega,hv'⟩ h
    omega

def layout (side : Bool) (fit : endAddr base k w < 2^b) : Plan b w where
  count := k
  mask := base+6*span k w
  aStride := stride side 100 w
  fStride := stride side 102 w
  atP := ptr side base k w
  space := by
    intro i hi u hu
    have h := offset hi w base side hu.2
    unfold endAddr at fit
    omega
  maskCap := fit
  step := fun i _ => localize side base k w i
  localSep := fun _ hi _ _ hu hv hne => apart side base w hi.le hi.le hu hv hne
  across := fun _ hi _ hj hne _ hu hu' _ hd => across side base hi hj hne hu hu' hd
  masks := by
    intro i hi j hj v hv hv'
    exact .inr ((offset hi.le w base side hv').trans (Nat.le_add_right _ _))

end WMI.GX.Net.Lane.Stream
