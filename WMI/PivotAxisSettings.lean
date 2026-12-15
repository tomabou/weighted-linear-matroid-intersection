import WMI.PivotAxisNative
import WMI.CostUnified

/-! # Uniform control space and the actual dyadic packet height

The spare exponent is selected before the input dimensions. Every
sizing proof works at the same width as the final outer program. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable {orig : State b} {C : Calls} {K R : ℝ}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

open WMI.StepTranspose WMI.Packed
variable {ρ σ κ : ℝ} {c : ℕ}

variable {setup left right : Cmd} {ha : A.admissible d} {M : ℕ}

variable {spare : ℕ}
open WMI.PivotCache.Seed

noncomputable def packetWidth (e : F ≃ Fin q) (hg : 8≤g) : ℕ :=
  (Bank.Packet.prepared e hg).choose

noncomputable def spareCost (P : Engines e η g h) (Q y j : ℕ) (setup left right : Cmd) :=
  q+4+(y+3)+(SortedStep.slot P+3)+P.cw false+P.cw true+
  packetWidth e P.min+packetWidth e (P.space (by decide : 0<1) (by decide : 1≤1)).right+
  (Cold.Enter.code P).span+(program (calls P Q setup left right) P y j).span+
  (ReverseMirror.Place.boot P).span

def widthPay (cw Q : ℕ) := cw*((3*(Q+4)+1)*4)

private theorem gap3 {k : ℕ} (hr : 0<r) (hn : r≤n) (hy : k+3≤y) :
    ptr k n+5+(n+r+r) ≤ ptr y n := by
  have z : 1+5+(n+r+r)≤(n+2)^3 := by
    have := Nat.mul_le_mul_left ((n+2)^2) (show 3≤n+2 by omega)
    nlinarith
  have x : 1≤ptr k n := Nat.pow_pos (by omega : 0<n+2)
  have v : ptr k n*(n+2)^3 ≤ ptr y n := by
    unfold ptr; rw [←pow_add];exact Nat.pow_le_pow_right (by omega) hy
  nlinarith [Nat.mul_le_mul_left (ptr k n) z]

private theorem log_mono (n r : ℕ) : logUnit n≤logUnit (Seed.cols r n) := by
  apply Nat.succ_le_succ
  by_contra! fail
  have lt := (Nat.log2_lt (by omega : Seed.cols r n+2≠0)).mp fail
  have ge := Nat.log2_self_le (by omega : n+2≠0)
  unfold Seed.cols at lt
  omega

private theorem depthFits (e : F ≃ Fin q) {k cw : ℕ} (hg : 8≤k)
    (le : packetWidth e hg ≤ cw) : Packet.Depth e k n (wordBits cw n) :=
  ⟨_,(Bank.Packet.prepared e hg).choose_spec,Nat.mul_le_mul_right _ le⟩

theorem settings (P : Engines e η g h) (A₀ : A.admissible d) (hg : 9≤g)
    (hη : 0≤η) (hy : P.reserve+3≤y) (mode : Full.Mode n r Q)
    (pad : spareCost P Q y j setup left right≤spare) (text : Program) :
    let cw := WMI.Cold.factor text q d (Unified.workExp d Q spare)
    Settings P r n d (wordBits cw n) (depth r n Q) Q y j
      (widthPay cw Q) setup left right ((r:ℝ)^η/Full.lanes n r Q) := by
  intro cw
  let H := depth r n Q
  let b := wordBits cw n
  let w := Unified.workExp d Q spare
  have hr := A₀.1
  have hn := A₀.2.1
  have D := Dyadic.canonical hr hn mode hη
  have hL : 2^H≤n+2 := D.lanes.trans (hn.trans (by omega))
  have grow : w ≤ cw := by unfold cw WMI.Cold.factor w;omega
  have lower : d+6+spare≤w := le_max_left _ _
  have increment : 3*(Q+4)≤w := le_max_right _ _
  have scale : cw≤b := Nat.le_mul_of_pos_right _ (by positivity)
  have small : 1≤cw := by omega
  have sw : logUnit n≤b := by
    exact Nat.le_mul_of_pos_left _ small
  have awake : 2^H≤b := D.fits.trans sw
  obtain ⟨_,_,room,_,alph⟩ := WMI.Cold.uniform e A text d w hn A₀.2.2.1
  have room₀ : ptr w n<2^b := (Nat.le_add_left _ _).trans_lt room
  have cap₀ := gap3 hr hn hy
  have cap₁ : ptr y n + 3*r < 2^b := by
    refine lt_of_le_of_lt ?_ room₀
    have lim : y+3≤w := by unfold spareCost at pad;omega
    have t := gap3 hr hn lim
    omega
  have cell : P.cell n<2^b :=
    ((Nat.le_add_right (P.cell n) 5).trans ((Nat.le_add_right _ _).trans cap₀)).trans_lt
      ((Nat.le_add_right _ _).trans_lt cap₁)
  have all : TwinDual.Room P (Packet.coords P r n H) H b :=
    PlaceFixed.room P (P.space hr hn) hg awake (D.fits.trans (log_mono n r)) hL
      (by have := (e 0).isLt;omega) alph cell (Packet.ident r n)
  have under : ptr (SortedStep.slot P+3) n<2^b := by
    exact (Nat.pow_le_pow_right (by omega : 0<n+2) (by unfold spareCost at pad;omega :
      SortedStep.slot P+3≤w)).trans_lt room₀
  have high : r^(3*(Q+4))<2^b :=
    ((Nat.pow_le_pow_left (by omega : r≤n+2) _).trans (Nat.pow_le_pow_right
      (by omega) increment)).trans_lt room₀
  have hword := Nat.lt_two_pow_self (n:=b)
  have hword' : wordBits cw n < 2^(wordBits cw n) := Nat.lt_two_pow_self
  unfold spareCost at pad
  refine ⟨⟨all,by omega,by omega,depthFits e P.min (by omega),
      depthFits e (P.space hr hn).right (by omega),under,rfl,hL,high⟩,
    Range.original text e A₀ (by omega : d+7≤w),?_,
    ⟨hL,cap₀,cap₁,by omega⟩,by omega,by omega,D,Dyadic.words hr hn mode cw⟩
  intro x
  exact Nat.mul_le_mul_right _ (show P.cw x≤cw by cases x <;> omega)


end Axis
end WMI.PivotCache.Rebase.Register
