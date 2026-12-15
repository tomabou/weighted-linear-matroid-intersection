import WMI.PivotResidentReprice
import WMI.StepColumnFixed

/-! # Fixed paired layout for the next numerical epoch

The two order tapes are consumed in situ.  The only mutable intervals
below the high scratch address are the selected original planes and
the two position maps.  In particular neither parked counters nor
the reset price tape have to be reconstructed. -/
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

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset WMI.Packed WMI.StepTranspose
variable [DecidableEq F] {orig : State b} {C : ℕ} {K R : ℝ} 
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}

namespace SortedStep
variable {ρ : ℝ}
set_option maxHeartbeats 440000

variable {ord : Shift r n}
open WMI.PivotCache.TwinDual.Recode

omit [DecidableEq F] in
theorem headroom (P : Engines e η g h) (n : ℕ) :
    P.cell n+5 ≤ ptr (slot P) n := by
  have x : 0<P.cell n := Nat.pow_pos (by omega : 0<n+2)
  have y : 8≤(n+2)^3 := Nat.pow_le_pow_left (by omega : 2≤n+2) 3
  have t : P.cell n*8≤ptr (slot P) n := by
    apply (Nat.mul_le_mul_left (P.cell n) y).trans
    change (n+2)^P.reserve * (n+2)^3 ≤ (n+2)^slot P
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by unfold Engines.reserve slot Engines.tier;omega)
  omega

omit [DecidableEq F] in
theorem wide (P : Engines e η g h) (n : ℕ) (hn : 0<n) (hi : ptr (slot P+3) n<2^b) :
    4*ptr (slot P) n<2^b := by
  refine lt_of_le_of_lt ?_ hi
  unfold ptr
  rw [pow_add,Nat.mul_comm 4]
  exact Nat.mul_le_mul_left _ ((show 4≤3^3 by decide).trans (Nat.pow_le_pow_left (by omega) _))

omit [DecidableEq F] in
theorem fixed (U : Cold.Primal P (PlaceFixed.layout P r n H perm) B s H hb)
    (empty : B.Empty) (hL : 2^H≤n+2) (lo : stop (PlaceFixed.layout P r n H perm) q H ≤ P.cell n)
    (hi : ptr (slot P+3) n<2^b)
    (L : s.reg 247=word b (2^H)) (D : s.reg 246=word b H)
    (FW : ∀ x, Position.Forward s (place (slot P) n x) (ord x)) :
    ∃ t k, Exec (Place.fixedCode P) s k t ∧ k≤Place.fixedFee P H r n ∧
      Cold.Primal P (PlaceFixed.layout P r n H ord) B t H hb ∧
      ∀ a : Word b, (a.val<SlotsInit.stop r n ∨
        (stop (PlaceFixed.layout P r n H perm) q H≤a.val ∧ a.val<ptr (slot P) n)) → t.mem a=s.mem a := by
  let Z := PlaceFixed.layout P r n H perm
  have M := U.room
  have ⟨E,_,near,wide⟩ := Place.numerical M lo hi
  have G := Place.geometry (η':=ord) M E near wide
  obtain ⟨t,k,run,fee,V,keep⟩ := Place.fixed_exec U empty lo hi L D (ord:=ord)
    (by intro x;cases x;exact FW false;exact FW true)
  have lim : stop Z q H+4≤P.cell n := PlaceFixed.stops_before_spill P M.old hL perm
  have top := headroom P n
  refine ⟨t,k,run,fee,V,?_⟩
  intro a ha
  have low := M.slots_low
  have aa : a.val<Place.startAt P n := by change a.val<ptr (slot P) n;omega
  have disj (x : Bool) : OffSide Z x (Place.slabs (Place.startAt P n) x) q H g h a.val := by
    rcases ha with ha|ha
    · exact G.low x _ ha
    apply Place.interval x _ aa
    · right
      have m : (Z.data x).map+Seed.cols r n≤start g h n false := M.mapHi x
      have prime : start g h n false≤ColumnBank.slab (Twin.side g h false) n q r (Seed.cols r n) :=
        (Nat.le_add_right _ _).trans ColumnBank.slab_low
      have bank : ColumnBank.slab (Twin.side g h false) n q r (Seed.cols r n)+
          ColumnCommit.words q H r (Seed.cols r n) ≤ bankTop q r n H g h false :=
        ColumnBank.slab_hi.trans (Nat.le_add_right _ _)
      have bound : bankTop q r n H g h false ≤ stop Z q H :=
        (Nat.le_add_right _ _).trans (M.bankStop false)
      exact m.trans (prime.trans ((Nat.le_add_right _ _).trans (bank.trans (bound.trans ha.1))))
    · right
      have bank : ColumnBank.slab (Twin.side g h x) n q r (Seed.cols r n)+
          ColumnCommit.words q H r (Seed.cols r n) ≤ bankTop q r n H g h x :=
        ColumnBank.slab_hi.trans (Nat.le_add_right _ _)
      have bound : bankTop q r n H g h x ≤ stop Z q H := (Nat.le_add_right _ _).trans (M.bankStop x)
      exact bank.trans (bound.trans ha.1)
  exact keep a (.inl aa) (disj false) (disj true)

end WMI.PivotCache.Rebase.Register.SortedStep
