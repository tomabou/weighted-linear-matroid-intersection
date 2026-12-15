import WMI.SearchDynamicEpilogue
import WMI.SearchPriceSelfWidth

/-! A dimension-independent polynomial box for the actual scalar-search
slab layout. This establishes the numerical side of the local width test,
not a time bound on unused virtual addresses. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open WMI.RAM WMI.Search WMI.GX.Net.Lane WMI.PivotCache.Seed
variable {r C b g N : ℕ}

private theorem powUp {x i j : ℕ} (h : 0<x) (le : i≤j) : x^i≤x^j :=
  Nat.pow_le_pow_right h le

private theorem leb {x : ℕ} (h : 1≤x) : x≤x*x := by nlinarith

private theorem linear {x : ℕ} (h : 1≤x) : x≤x^2 := by rw [pow_two]; exact leb h

theorem size_stride (hr : 0<r) (R : r≤N) (C₀ : C≤N) (B : b≤N) :
    stride r C b N g≤(N+2)^(g+20) := by
  let T := N+2
  have a : 2≤T := by unfold T;omega
  have tp : 0<T := by omega
  have cr : C≤T := by unfold T;omega
  have rr : r≤T := by unfold T;omega
  have br : b≤T := by unfold T;omega
  have L : T≤T^2 := linear (by omega)
  have L₀ : 1≤T^2 := Nat.pow_pos tp
  have Le : T^2≤T^(g+3) := powUp tp (by omega)
  have Le₀ : T^3≤T^(g+3) := powUp tp (by omega)
  have tot : Cuts.total r≤4*T := (Cuts.small hr).trans (Nat.mul_le_mul_left _ rr)
  have pl : planes r≤16*T := by
    have H := PanelLease.le_planes r
    omega
  have md : mass r C≤132*T^2 := by
    have H := Nat.mul_le_mul (show 32*C+1≤33*T by omega) tot
    have M : (33*T)*(4*T)=132*T^2 := by ring
    exact H.trans_eq M
  have hd : headerDelta r C≤142*T^2 := by
    have H := Nat.mul_le_mul (show C+r≤2*T by omega) pl
    have M : (2*T)*(16*T)=32*T^2 := by ring
    unfold headerDelta
    nlinarith only [H.trans_eq M,L,cr]
  have hs : headerStride r C b≤147*T^2 := by
    have H := Nat.mul_le_mul cr (show planes r+1≤17*T by omega)
    have M : T*(17*T)=17*T^2 := by ring
    unfold headerStride
    nlinarith only [H.trans_eq M,L,L₀,cr,br]
  have ct : count r C b≤930*T^3 := by
    have H := Nat.mul_le_mul hs tot
    have M : (147*T^2)*(4*T)=588*T^3 := by ring
    have h₁ := powUp tp (by decide : 2≤3)
    have h₂ : 1≤T^3 := Nat.pow_pos tp
    unfold count
    nlinarith only [H.trans_eq M,hd,h₁,h₂]
  have span : Build.span (Cuts.height r)≤24*T := by
    have H := Nat.mul_le_mul_left 6 tot
    unfold Build.span
    change 6*Cuts.total r-5≤24*T
    omega
  have d : dist r≤208*T := by unfold dist;omega
  have E : offset N g=2*T^(g+3) := rfl
  have st : step r C b N g≤1602*T^(g+3) := by
    have H := Nat.mul_le_mul cr br
    rw [←pow_two] at H
    unfold step
    rw [E]
    nlinarith only [md,Le,L,L₀,cr,H]
  have ex : extent r C b N g≤42000*T^(g+4) := by
    have Lg : T^(g+3)≤T^(g+4) := powUp tp (by omega)
    have H := Nat.mul_le_mul (show Build.span (Cuts.height r)+1≤25*T by omega) st
    have M : (25*T)*(1602*T^(g+3))=40050*T^(g+4) := by
      rw [show g+4=g+3+1 by omega,pow_succ]
      ring
    unfold extent
    nlinarith only [H.trans_eq M,ct,d,L,Le,Le₀,Lg]
  have str : stride r C b N g≤43000*T^(g+4) := by
    have Lg : T^2≤T^(g+4) := powUp tp (by omega)
    unfold stride
    nlinarith only [ex,md,L₀,Lg]
  have Z : 43000≤T^16 := (by norm_num : 43000≤2^16).trans (Nat.pow_le_pow_left a _)
  change stride r C b N g≤T^(g+20)
  refine str.trans ?_
  rw [show g+20=(g+4)+16 by omega,pow_add T (g+4) 16]
  calc
    43000*T^(g+4) = T^(g+4)*43000 := Nat.mul_comm _ _
    _ ≤ T^(g+4)*T^16 := Nat.mul_le_mul_left _ Z

theorem size_trials (hr : 0<r) (R : r≤N) (C₀ : C≤N) (B : b≤N) :
    stride r C b N g*(r+1)≤(N+2)^(g+21) := by
  have := Nat.mul_le_mul (size_stride (g:=g) hr R C₀ B) (show r+1≤N+2 by omega)
  rwa [←pow_succ,show g+20+1=g+21 by omega] at this

theorem native_width (hr : 0<r) (R : r≤N) (C₀ : C≤N) (B : b≤N) (_bits : 1<b)
    (base : ℕ) (baseRoom : base≤(N+2)^(g+21))
    (words : WMI.Contract.wordBits (g+22) N≤b) :
    base+stride r C b N g*(r+1)<2^b := by
  have cb := size_trials (g:=g) hr R C₀ B
  have H : base+stride r C b N g*(r+1)≤(N+2)^(g+22) := by
    rw [show g+22=g+21+1 by omega,pow_succ]
    have M := Nat.mul_le_mul_left ((N+2)^(g+21)) (show 2≤N+2 by omega)
    rw [Nat.mul_two] at M
    omega
  exact H.trans_lt (local_power_fit (by omega) words)

private theorem log_bound (r x c : ℕ) (p : 0<x) (size : x≤2^c*r) :
    x.log2+1≤logUnit r+c := by
  have R : r<2^logUnit r := by
    unfold logUnit
    exact (show r<r+2 by omega).trans Nat.lt_log2_self
  have P := Nat.mul_lt_mul_of_pos_left R (Nat.two_pow_pos c : 0<(2:ℕ)^c)
  rw [←pow_add,Nat.add_comm c] at P
  exact Nat.succ_le_of_lt ((Nat.log2_lt p.ne').mpr (size.trans_lt P))

theorem clock_bound (hr : 0<r) (hb : 1<b) :
    geoTicks r b g+3≤8*b+8*logUnit r+2*g+130 := by
  have H₀ := log_bound r (2*r) 1 (by omega) (by simp)
  have H₁ := log_bound r (5*r+1) 3 (by omega) (by norm_num;omega)
  have D := Nat.log2_le_self (b-1)
  unfold geoTicks shapeTicks
  omega

end WMI.Search.Build.Rebase.DynamicLayout

