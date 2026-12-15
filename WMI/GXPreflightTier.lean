import WMI.GXCompactSource
import WMI.SearchDynamicQueue
import WMI.SearchDynamicPrologue

/-! Derive the low fixed-area lease, compact root archive and radix
pass capacity simultaneously, without bounding b in terms of rank. -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Cost WMI.Contract WMI.Packed.Walk
open WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.Search.Build.Rebase WMI.Search.Build.Rebase.DynamicLayout
variable {F : Type} [Field F] {q r n b g h y w : ℕ} {e : F ≃ Fin q} {η : ℝ}

theorem radix_sufficient (hr : 0<r)
    (width : wordBits (DynamicLayout.degree w y+2) (Window b r n)≤b) :
    Radix.baseBits (2*Seed.cols r n)*8≤b := by
  let m := Window b r n
  have ht := Nat.lt_log2_self (n:=m+2)
  have big : (2*Seed.cols r n).log2 < (m+2).log2+2 := by
    apply (Nat.log2_lt (by unfold Seed.cols;omega : 2*Seed.cols r n ≠ 0)).mpr
    rw [pow_add]
    have : Seed.cols r n ≤ m := Nat.le_add_right _ _
    omega
  have lower : 16*((m+2).log2+1)≤b :=
    (Nat.mul_le_mul_right _ (show 16≤DynamicLayout.degree w y+2 by
      unfold DynamicLayout.degree;omega)).trans width
  unfold Radix.baseBits
  omega

theorem tier_bounds (P : Engines e η g h) (sp : Twin.Space q r n g h)
    (hy : 3≤y) (width : wordBits (DynamicLayout.degree w (P.tier y)+2) (Window b r n)≤b) :
    Radix.baseBits (2*Seed.cols r n)*8≤b ∧
    P.cell n+5+(n+r+r)≤ptr (P.tier y) n ∧
    ptr (P.tier y) n+3*r<2^b := by
  have hr := sp.pos
  have hn := sp.rank
  have low := (P.region y sp).2
  have direct : 4+3*n ≤ (n+2)^y :=
    (show 4+3*n ≤ (n+2)^3 by nlinarith [Nat.zero_le (n^3)]).trans (Nat.pow_le_pow_right (by omega) hy)
  have localN : n≤Window b r n := by unfold Window Keys Seed.cols;omega
  have base : ptr (P.tier y) n+3*r+5≤(Window b r n+2)^DynamicLayout.degree w (P.tier y) :=
    (start_le hr hn localN (show 1≤P.tier y by unfold Engines.tier;omega)).trans
      (Nat.pow_le_pow_right (by omega) (by unfold DynamicLayout.degree;omega))
  have high := margin_at width
  exact ⟨radix_sufficient hr width,by omega,by omega⟩

end WMI.PivotCache.Rebase.Register.Preflight
