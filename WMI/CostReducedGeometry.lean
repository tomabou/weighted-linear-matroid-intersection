import WMI.CostReducedRoom
import WMI.CostReducedTerminal

/-! Address separation for physical reduced intersection. All constants
are natural-number word counts. The high profile is never relocated
during boot or scalar chosen processing. -/
namespace WMI.Cost.WideOuter.Reduced.Geometry
open WMI.Cold WMI.Cost.WideFull
variable {r n k qB P b : ℕ}

def originalEnd (r n : ℕ) := scratch r n+n+r
def slotsEnd (r k : ℕ) := Slots.base r k+10*r
def threshold (r qB : ℕ) := r^(3*(qB+4))
def floor (r qB : ℕ) := originalEnd r (threshold r qB+1)
def compactBase (r k : ℕ) := k+r+2

theorem original_closed (r n : ℕ) : originalEnd r n=2*(r+1)*n+r+2 := by
  unfold originalEnd scratch right left
  ring

theorem slots_closed (r k : ℕ) : slotsEnd r k=2+12*k+2*r*k+21*r := by
  unfold slotsEnd Slots.base scratch right left
  ring

theorem floor_closed (r qB : ℕ) :
    floor r qB=2*(r+1)*(threshold r qB+1)+r+2 :=
  original_closed r _

theorem floor_le (wide : Mode n r qB) (high : originalEnd r n≤P) : floor r qB≤P := by
  have hn : threshold r qB+1≤n := wide.1
  have h := Nat.mul_le_mul_left (2*(r+1)) hn
  rw [floor_closed]
  rw [original_closed] at high
  omega

theorem slots_small (hr : 2≤r) (hk : k≤r^2) : slotsEnd r k≤r^7 := by
  have hh : 12*k≤12*r^2 := Nat.mul_le_mul_left 12 hk
  have hk' : 2*r*k≤2*r^3 := by
    calc
      _ ≤ 2*r*r^2 := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  have hr' : 2*r≤r^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right r hr
  have hpow : 2*r^2≤r^3 := by
    calc
      _ ≤ r*r^2 := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  have hfac : 14≤r^4 :=
    (by decide : 14≤2^4).trans (Nat.pow_le_pow_left hr 4)
  have hd : 14*r^3≤r^7 := by
    calc
      _ ≤ r^4*r^3 := Nat.mul_le_mul_right _ hfac
      _ = _ := by rw [←pow_add]
  rw [slots_closed]
  omega

theorem slots_threshold (hr : 2≤r) (hk : k≤r^2) : slotsEnd r k≤threshold r qB :=
  (slots_small hr hk).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem compactBase_le (hr : 2≤r) (hk : k≤r^2) : compactBase r k≤r^3 := by
  have h1 : 2*r≤r^2 := by simpa only [pow_two] using Nat.mul_le_mul_right r hr
  have h2 : 2*r^2≤r^3 := by
    calc
      _ ≤ r*r^2 := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  unfold compactBase
  omega

theorem compactPower (hr : 2≤r) (hk : k≤r^2) {d : ℕ} (hd : d≤qB+4) :
    (compactBase r k)^d≤threshold r qB := by
  calc
    _ ≤ (r^3)^d := Nat.pow_le_pow_left (compactBase_le hr hk) d
    _ = r^(3*d) := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem boot_before_input_end (hr : 2≤r) (hk : k≤r^2) (wide : Mode n r qB) :
    slotsEnd r k<scratch r n := by
  have hT : threshold r qB<n := wide.1
  have hB : slotsEnd r k≤threshold r qB := slots_threshold hr hk
  unfold scratch right left
  omega

theorem material_before_boot : scratch r k+k+r≤slotsEnd r k := by
  unfold slotsEnd Slots.base
  omega

theorem marshal_before_basis : lowProfile r+1+k≤lowBasis r k := by
  unfold lowProfile lowBasis Slots.base scratch right left
  omega

theorem basis_before_slots : lowBasis r k+r≤slotsEnd r k := by
  unfold lowBasis slotsEnd
  omega

/-- Both the singleton/dummy boot and final marshal have their native
word bounds, while reduced materialization stays below the original
input end even before the profile is considered. -/
theorem boot_marshal (hr : 2≤r) (hk : k≤r^2) (wide : Mode n r qB)
    (high : originalEnd r n≤P) (pFit : P+1+k≤2^b) :
    scratch r k+k+r≤scratch r n ∧
    slotsEnd r k<P ∧ slotsEnd r k<2^b ∧
    lowProfile r+1+k≤P ∧ lowProfile r+1+k≤lowBasis r k ∧ lowBasis r k+r<2^b := by
  have hs := boot_before_input_end hr hk wide
  have hM : scratch r k+k+r≤slotsEnd r k := material_before_boot
  have hL : lowProfile r+1+k≤lowBasis r k := marshal_before_basis
  have hR : lowBasis r k+r≤slotsEnd r k := basis_before_slots
  unfold originalEnd at high
  exact ⟨by omega,by omega,by omega,by omega,hL,by omega⟩

/-- Exact symbolic spare before the profile, so callers with a bespoke
kernel arena need only bound its actual word count, not fit it into an
arbitrary guessed layout exponent. -/
theorem chosen_room (hr : 2≤r) (hk : k≤r^2) (wide : Mode n r qB)
    (high : originalEnd r n≤P) {words : ℕ}
    (size : words≤floor r qB-slotsEnd r k-1) : slotsEnd r k+words<P := by
  have hP := floor_le wide high
  have hT : slotsEnd r k≤threshold r qB := slots_threshold hr hk
  have hF := floor_closed r qB
  have hT' := Nat.mul_le_mul_right (threshold r qB+1) (show 1≤2*(r+1) by omega)
  rw [Nat.one_mul] at hT'
  omega

/-- A useful conventional arena reserve of degree qB+4 in the
compact envelope k+r+2. Up to 2r+1 such slabs fit past the fixed boot.
A kernel may also place its own blocks anywhere below this proved end. -/
theorem conventional (hr : 2≤r) (hk : k≤r^2) (wide : Mode n r qB)
    (high : originalEnd r n≤P) {d s : ℕ} (hd : d≤qB+4) (hs : s≤2*r+1) :
    slotsEnd r k+s*(compactBase r k)^d<P := by
  have p := compactPower hr hk hd
  have hS : slotsEnd r k≤threshold r qB := slots_threshold hr hk
  have ht : s*(compactBase r k)^d≤(2*r+1)*threshold r qB := Nat.mul_le_mul hs p
  have h₁ := floor_le wide high
  rw [floor_closed] at h₁
  have hmul : 2*(r+1)*(threshold r qB+1) =
      (2*r+1)*threshold r qB+threshold r qB+2*(r+1) := by ring
  rw [hmul] at h₁
  omega

/-- At the smallest legally wide size for rank 2 and k=r², one slab
of the next power need not fit at all. Thus qB+4 is the largest
universally safe degree for the literal conventional base k+r+2
from this high-profile lower bound alone. -/
theorem next_power_counterexample (qB : ℕ) :
    ∃ n P, Mode n 2 qB ∧ originalEnd 2 n=P ∧
      P < (compactBase 2 4)^(qB+5) := by
  let T := threshold 2 qB
  let n := T+1
  have hT : 4096≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 12≤3*(qB+4) by omega)
  have log : 2≤n.log2 := (Nat.le_log2 (n:=n) (k:=2) (by dsimp [n];omega)).mpr
    (by dsimp [n];omega)
  have lm : 4≤n.log2*n.log2 := Nat.mul_le_mul log log
  have hW : Mode n 2 qB := ⟨by change T<T+1;omega,by omega⟩
  refine ⟨n,originalEnd 2 n,hW,rfl,?_⟩
  have eq₁ : originalEnd 2 n=6*T+10 := by rw [original_closed];dsimp [n];omega
  have eq₂ : (compactBase 2 4)^(qB+5)=8*T := by
    change 8^(qB+5)=8*2^(3*(qB+4))
    rw [show qB+5=qB+4+1 by omega,pow_succ,Nat.mul_comm 8]
    rw [pow_mul]
    rfl
  rw [eq₁,eq₂]
  omega

end WMI.Cost.WideOuter.Reduced.Geometry
