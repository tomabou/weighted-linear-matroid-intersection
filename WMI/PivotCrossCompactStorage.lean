import WMI.PivotCrossCompactData
import WMI.PivotMirror

/-! # The unused following packet is address-safe in the compact bank
The V allocation has one spare term row and the baseline allocation
has one spare matrix row. These prove address safety for the extra
word-packet fetch, with no assertion about its decoded contents.
-/
namespace WMI.PivotCache.CrossBlock
open WMI.Packed WMI.PivotCache.FlushBoot
variable {b raw q r n L before p valid off k : ℕ}

theorem interval_packets
    (hv : 0<valid) (bound : before*L+off+(p*L+valid)≤Rows.parts n L*L) :
    before+(p+1)≤Rows.parts n L := by
  by_contra! h
  have h' : Rows.parts n L≤before+p := by omega
  have H := Nat.mul_le_mul_right L h'
  rw [Nat.add_mul] at H
  omega

theorem compact_address {i : ℕ}
    (hn : 0<n) (hL : 0<L) (bound : before+(p+1)≤Rows.parts n L) :
    let G := Mirror.layout b raw q r n L
    (i<k → k≤r →
      G.pR+before*q+i*G.sR+(p+2)*q≤G.addr) ∧
    (i<r → G.addr+before*q+i*G.ds+(p+2)*q≤G.scratch) := by
  intro G
  let w := Rows.parts n L
  have wpos : 0<w := by unfold w; rw [Rows.parts_step hn hL];omega
  have wle : w≤n := Rows.parts_le hL
  have off : (before+(p+2))*q≤(w+1)*q :=
    Nat.mul_le_mul_right q (by omega)
  have eq : before*q+(p+2)*q=(before+(p+2))*q := by ring
  have off' : before*q+(p+2)*q≤w*q+q := by
    calc
      _ = (before+(p+2))*q := eq
      _ ≤ (w+1)*q := off
      _ = _ := Nat.succ_mul _ _
  have qW : q≤w*q := by
    simpa using Nat.mul_le_mul_right q wpos
  have wN := Nat.mul_le_mul_right q wle
  have qN : q≤n*q := qW.trans wN
  have gR : G.sR=w*q := rfl
  have gD : G.ds=w*q := rfl
  have gA : G.addr=G.pR+(r+1)*(n*q) := rfl
  have gS : G.scratch=G.addr+(r+1)*(w*q) := rfl
  constructor
  · intro hi hk
    have hi' := Nat.mul_le_mul_right (w*q) (show i+1≤r by omega)
    have hq := Nat.mul_le_mul_left r wN
    rw [Nat.succ_mul] at hi'
    rw [gR,gA,Nat.succ_mul r (n*q)]
    omega
  · intro hi
    have hi' := Nat.mul_le_mul_right (w*q) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hi'
    rw [gD,gS,Nat.succ_mul r (w*q)]
    omega

end WMI.PivotCache.CrossBlock

