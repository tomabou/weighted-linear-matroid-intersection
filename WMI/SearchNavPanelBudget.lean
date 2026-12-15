import WMI.SearchNavPanelFee
import WMI.SearchCutoffPad
import WMI.GXSerial

/-! The genuine per-node stripe sizes sum to one rank-window inventory per
depth. The full native header loop is therefore near-linear even when
one individual slice is much larger than the rank. -/
namespace WMI.Search.Build.Nav.Sweep
open WMI.Search WMI.GX.Net
variable {b r n : ℕ}

theorem height_rank (hr : 0 < r) : Cuts.height r ≤ 2*((r+2).log2+1) := by
  have e := Nat.lt_log2_self (n:=r+2)
  have H : r*2 < 2^((r+2).log2+1+1) := by
    rw [Nat.pow_succ]
    omega
  have V := (Nat.log2_lt (show r*2≠0 by omega)).mpr H
  unfold Cuts.height
  omega

theorem stripe_budget (G : Grid b) (d T L : ℕ) (first : Bool→ℕ→ℕ)
    (ordered : Monotone G.cut) (anti : ∀ side, Antitone (first side)) (lanes : 0 < L)
    (hr : 0 < r) (hn : r ≤ n) (height : G.height=Cuts.height r)
    (left : first false (G.cut 0)-first false (G.cut (2^G.height)) ≤ n+2*r)
    (right : first true (G.cut 0)-first true (G.cut (2^G.height)) ≤ r) :
    (14*G.height+12)*(2^G.height-1) +
        bill (stripeFee G d T (Lane.planes r) L first) 1 (2^G.height-1) + 4 ≤
      (1800+4*T)*n*((r+2).log2+1)^2 := by
  let W := (r+2).log2+1
  have P : 0 < W := by unfold W;omega
  have H : G.height ≤ 2*W := by rw [height];exact height_rank hr
  have cap : 2^G.height-1 ≤ 4*n := by
    have C := Cuts.small hr
    change 2^Cuts.height r ≤ 4*r at C
    rw [height]
    omega
  have width := Lane.planes_le r
  have stripes : 14*(Lane.planes r+1)+34 ≤ 188*W := by unfold W;omega
  have inside : (first false (G.cut 0)-first false (G.cut (2^G.height)))+
    (first true (G.cut 0)-first true (G.cut (2^G.height))) ≤4*n := by omega
  have slots := Nat.mul_le_mul H inside
  have outputs := Nat.mul_le_mul stripes slots
  have launch := Nat.mul_le_mul_left (T+2) cap
  have nav := Nat.mul_le_mul (show 14*G.height+12 ≤ 40*W by omega) cap
  have cost := stripe_fee_bound G d T (Lane.planes r) L first ordered anti lanes
  have le : 1 ≤ W := P
  have M : n ≤ n*W^2 := by
    calc
      n = n*1 := (Nat.mul_one n).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.pow_pos P))
  have MW : n*W ≤ n*W^2 := by
    exact Nat.mul_le_mul_left _ (by rw [pow_two];exact Nat.le_mul_of_pos_right _ P)
  have e1 : 188*W*(2*W*(4*n))=1504*(n*W^2) := by ring
  have e2 : 40*W*(4*n)=160*(n*W) := by ring
  have e3 : (T+2)*(4*n)=(4*T+8)*n := by ring
  rw [e1] at outputs
  rw [e2] at nav
  rw [e3] at launch
  have L := Nat.mul_le_mul_left (4*T+8) M
  have LC := launch.trans L
  rw [show (4*T+8)*(n*W^2)=(4*T)*(n*W^2)+8*(n*W^2) by ring] at LC
  have e4 : (1800+4*T)*n*W^2=1800*(n*W^2)+(4*T)*(n*W^2) := by ring
  have N0 : 1≤n*W^2 := by have := hr.trans_le hn;omega
  have Q := Nat.mul_le_mul_left (4:ℕ) N0
  rw [Nat.mul_one] at Q
  change _ ≤ (1800+4*T)*n*W^2
  rw [e4]
  omega

end WMI.Search.Build.Nav.Sweep
