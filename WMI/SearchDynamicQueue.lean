import WMI.SearchDynamicBudget

/-! Headroom for retained problems with fixed rank and arbitrarily large
original inputs. Their journal is at a high half-word address, so unlike
a fixed power of the retained width it is still above slabs whose
headers contain original-word-sized tapes. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Search WMI.GX.Net.Lane WMI.PivotCache.Seed
variable {r C b g N y : ℕ}

def journal (b : ℕ) : ℕ := 2^(b-1)-1

def degree (g y : ℕ) : ℕ := max (g+21) (y+2)+1

theorem pow_split (h : 1<b) : 4*2^(b-2)=2^b := by
  calc
    4*2^(b-2)=2^(b-2+2) := by
      rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm]
    _=2^b := by congr 1;omega

theorem journal_enough {A : ℕ} (hb : 1<b) (hq : 4*A<2^b) : A≤journal b := by
  have H := pow_split hb
  have p : 2^b=2^((b-1)+1) := by congr 1;omega
  rw [pow_succ] at p
  unfold journal
  omega

theorem journal_end {A : ℕ} (hb : 1<b) (hq : 4*A<2^b) : journal b+A<2^b := by
  have p : 2^b=2^((b-1)+1) := by congr 1;omega
  rw [pow_succ] at p
  unfold journal
  omega

theorem margin_at {b N D : ℕ} (width : WMI.Contract.wordBits (D+2) N≤b) :
    4*(N+2)^D<2^b := by
  have U := local_power_fit (show 0<D+2 by omega) width
  have Q : 4≤(N+2)^2 := Nat.pow_le_pow_left (by omega : 2≤N+2) 2
  refine lt_of_le_of_lt ?_ U
  rw [Nat.pow_add]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right ((N+2)^D) Q

theorem start_le {k : ℕ} (_h : 0<r) (rk : r≤k) (hn : k≤N) (hy : 1≤y) :
    (k+2)^y+3*r+5≤(N+2)^(y+2) := by
  have U := Nat.pow_le_pow_left (show k+2≤N+2 by omega) y
  have t : N+2≤(N+2)^y := by
    exact (pow_one (N+2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hy)
  have f : 3*r+5≤3*(N+2) := by omega
  have s : 4≤(N+2)^2 := Nat.pow_le_pow_left (show 2≤N+2 by omega) 2
  have d := Nat.mul_le_mul_left ((N+2)^y) s
  rw [Nat.pow_add] 
  exact (show (k+2)^y+3*r+5≤4*((N+2)^y) by omega).trans (by
    rw [Nat.mul_comm 4]
    exact d)

theorem queue_bounds {k : ℕ} (hr : 0<r) (rk : r≤k) (kN : k≤N)
    (C₀ : C≤N) (B : b≤N) (hb : 1<b) (hy : 1≤y)
    (W : WMI.Contract.wordBits (degree g y+2) N≤b) :
    (k+2)^y+3*r+5+stride r C b N g*(r+1)≤journal b ∧
      journal b+mass r C<2^b := by
  let T := N+2
  let D := max (g+21) (y+2)
  have A : (k+2)^y+3*r+5≤T^D :=
    (start_le hr rk kN hy).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have S : stride r C b N g*(r+1)≤T^D :=
    (size_trials hr (rk.trans kN) C₀ B).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have total : (k+2)^y+3*r+5+stride r C b N g*(r+1)≤(N+2)^degree g y := by
    change _≤T^(D+1)
    rw [Nat.pow_succ]
    have M := Nat.mul_le_mul_left (T^D) (show 2≤T by unfold T;omega)
    rw [Nat.mul_two] at M
    omega
  have H := margin_at W
  have cap : mass r C≤(N+2)^degree g y := by
    have a : 2*mass r C≤stride r C b N g := by unfold stride;omega
    have d : stride r C b N g≤stride r C b N g*(r+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact ⟨total.trans (journal_enough hb H),
    lt_of_le_of_lt (Nat.add_le_add_left cap _) (journal_end hb H)⟩

end WMI.Search.Build.Rebase.DynamicLayout

