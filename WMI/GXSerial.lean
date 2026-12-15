import WMI.GXCodes
import WMI.GXPlanes

/-!
# One modular subtraction suffices for a coded exchange

Concatenate a short quotient rank and the low bits. Reserve *two*
positions above all ranks for absent keys. A missing free quotient
then forces wraparound even after adding the source distance. The
wraparound result exceeds every possible old distance, so clipping
is implicit in the final comparison.
-/

namespace WMI.GX.Net.Lane
open WMI.GX.Bits
variable {r : ℕ}

def planes (r : ℕ) := 2*((5*r+1).log2+1)+2

theorem capacity (r : ℕ) : 2^planes r = 4*(radix r)^2 := by
  rw [planes,pow_add,mul_comm 2 _,pow_mul]
  unfold radix
  ring

theorem planes_le (r : ℕ) : planes r ≤ 2*(r+2).log2 + 10 := by
  have hh : 5*r+1 < 2^((r+2).log2+4) := by
    rw [pow_add]
    have := Nat.lt_log2_self (n:=r+2)
    omega
  have := (Nat.log2_lt (by omega : 5*r+1 ≠ 0)).mpr hh
  unfold planes
  omega

def liftKey (S : Finset ℤ) (q : ℤ) :=
  if q ∈ S then index S q else S.card+1

def serial (z : Fin r → ℤ) (x : ℤ) :=
  let p := radix r
  p * liftKey (table p z) (x/p) + low p x

theorem serial_bound (z : Fin r → ℤ) (x : ℤ) :
    serial z x < 2*(radix r)^2 := by
  let p := radix r
  have hp : 5*r+1 < p := (radix_size r).1
  have hh := (low_spec (show 0 < p by omega) x).1
  let S := table p z
  have ht : S.card ≤ 2*r := table_size _ _
  have hk : liftKey S (x/p) ≤ 2*p-1 := by
    have hq := index_le S (x/p)
    unfold liftKey
    split <;> omega
  change p * liftKey S (x/p) + low p x < 2*p^2
  have hm := Nat.mul_le_mul_left p (show liftKey S (x/p)+1 ≤ 2*p by omega)
  nlinarith

theorem serial_fit (z : Fin r → ℤ) (x : ℤ) {t : ℕ} (ht : t ≤ 5*r+1) :
    t + serial z x < 2^planes r := by
  rw [capacity]
  have hp := (radix_size r).1
  have hh := serial_bound z x
  nlinarith [Nat.le_mul_of_pos_right (radix r) (show 0 < radix r by omega)]

theorem serial_small (z : Fin r → ℤ) (x : ℤ) : serial z x < 2^planes r :=
  by simpa using serial_fit z x (t:=0) (Nat.zero_le _)

theorem shifted (z : Fin r → ℤ) (i : Fin r) (x : ℤ) (hx : x ≤ z i)
    {t old v : ℕ} {out : Bool} (ht : t ≤ 5*r+1) (ho : old ≤ 5*r+1)
    (hv : v < 2^planes r)
    (sub : Spec .minus (planes r) (t + serial z (z i)) (serial z x) false v out) :
    min v old = min (t + delta z i x) old := by
  let p := radix r
  let S := table p z
  have hp : 5*r+1 < p := (radix_size r).1
  have pos : 0 < p := by omega
  have hp' : (0:ℤ) < p := by omega
  have hf : low p x < p := (low_spec pos x).1
  have hb : low p (z i) < p := (low_spec pos (z i)).1
  have hi : z i / p ∈ S := (keys p z i).1
  have prev : z i / p - 1 ∈ S := (keys p z i).2
  have he : serial z (z i) = p * index S (z i/p) + low p (z i) := by
    change p * liftKey S _ + low p _ = _
    rw [liftKey,ite_eq_left hi]
  have hx' : serial z x = p * liftKey S (x/p) + low p x := rfl
  have hl : x/(p:ℤ) ≤ z i/p := Int.ediv_le_ediv hp' hx
  rw [delta_eq z i hx]
  by_cases hxq : x/(p:ℤ) ∈ S
  · rw [liftKey,ite_eq_left hxq] at hx'
    have h₁ := (low_spec pos (z i)).2
    have h₂ := (low_spec pos x).2
    rcases lt_or_eq_of_le hl with h|h
    · by_cases near : z i / (p:ℤ) - 1 = x/p
      · have hh := (index_prev hi prev).mpr near
        rw [hh,Nat.mul_add,Nat.mul_one] at he
        rw [←near,mul_sub,mul_one] at h₂
        have hz := (borrow sub hv).2 (by omega)
        omega
      · have hg : x/(p:ℤ) < z i/p-1 := by omega
        have h₃ := index_strict hxq prev hg
        have h₄ := (index_prev hi prev).mpr (rfl : z i / (p:ℤ)-1 = _)
        have hm := Nat.mul_le_mul_left p (show index S (x/p)+2 ≤ index S (z i/p) by omega)
        rw [Nat.mul_add] at hm
        have hh := mul_le_mul_of_nonneg_left
          (show x/(p:ℤ)+2 ≤ z i/p by omega) hp'.le
        rw [mul_add] at hh
        have hz := (borrow sub hv).2 (by omega)
        omega
    · rw [h] at hx' h₂
      have hz := (borrow sub hv).2 (by omega)
      omega
  · rw [liftKey,ite_eq_right hxq] at hx'
    have hm := Nat.mul_le_mul_left p (show index S (z i/p)+1 ≤ S.card from index_lt hi)
    rw [Nat.mul_add,Nat.mul_one] at hm hx'
    have hz := (borrow sub hv).1
    rw [decide_eq_true (by omega : t + serial z (z i) < serial z x)] at hz
    rw [hz,Spec,Bool.toNat_false,Bool.toNat_true,mul_one,capacity] at sub
    have hh := serial_bound z x
    have hg : x/(p:ℤ) + 2 ≤ z i/p := by
      have h₁ : x/(p:ℤ) ≠ z i/p := by intro e; exact hxq (e ▸ hi)
      have h₂ : x/(p:ℤ) ≠ z i/p-1 := by intro e; exact hxq (e ▸ prev)
      omega
    have hgap := mul_le_mul_of_nonneg_left hg hp'.le
    rw [mul_add] at hgap
    have h₁ := (low_spec pos (z i)).2
    have h₂ := (low_spec pos x).2
    have hsize : 5*r+1 ≤ (radix r)^2 := by
      have : p ≤ p^2 := by nlinarith
      exact hp.le.trans this
    omega

end WMI.GX.Net.Lane
