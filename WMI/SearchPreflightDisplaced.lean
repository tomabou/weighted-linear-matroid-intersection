import WMI.SearchDynamicQueue

/-! The enclosing address of a live clipped slab is polynomial in the
local arithmetic dimensions even though the global journal address is
near half the original word range. Do not bound the journal by this
local polynomial. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Search WMI.Search.Build.Rebase
variable {b r k C N g y h : ℕ}

theorem displaced_out (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b)
    (hr : 0<r) (rk : r≤k) (kN : k≤N) (CN : C≤N) (bN : b≤N)
    (hy : 1≤y) (hh : h≤r) :
    let base := (k+2)^y+3*r+5
    let D := physical r C N g base keys twins
    (D.mobile base h).out (D.start base h)≤(N+2)^degree g y := by
  intro base D
  let e := max (g+21) (y+2)
  have A : base≤(N+2)^e :=
    (start_le hr rk kN hy).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have S : stride r C b N g*(r+1)≤(N+2)^e :=
    (size_trials hr (rk.trans kN) CN bN).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have M : (N+2)^e*2≤(N+2)^e*(N+2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [mobile_out,extent_eq]
  change base+stride r C b N g*h+extent r C b N g≤(N+2)^degree g y
  have L := Nat.mul_le_mul_left (stride r C b N g) hh
  have K : extent r C b N g≤stride r C b N g := by unfold stride;omega
  rw [degree,Nat.pow_succ]
  rw [Nat.mul_succ] at S
  unfold e at A S M
  omega

end WMI.Search.Build.Rebase.DynamicLayout
