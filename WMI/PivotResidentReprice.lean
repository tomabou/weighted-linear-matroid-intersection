import WMI.PivotResidentRank
import WMI.PivotRegisterHeight
import WMI.GXExportDispatch

/-! # From the actual failed search to the two physical radix outputs

The controller runs the repair program, reads the live normalized ranks,
sorts the absolute column IDs on each side, and computes its packing
height. Both order tapes are at fixed polynomial offsets and the low
solver (including its retained high pins) remains intact. -/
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
set_option maxHeartbeats 450000

abbrev slot (P : Engines e η g h) := P.tier (q+25)

omit [DecidableEq F] in
theorem slab (P : Engines e η g h) (hr : 0<r) (hn : r≤n)
    (low : Seed.limit r n ≤ P.cell n) (fit : 4*ptr (slot P) n<2^b) :
    Space b r n (slot P) := by
  let j := slot P
  have z : 16≤j := by unfold j slot Twin.Engines.tier;omega
  have d : P.cell n≤ptr j n :=
    Nat.pow_le_pow_right (by omega) (by unfold j slot Twin.Engines.tier Twin.Engines.reserve;omega)
  have g : Seed.cols r n≤3*n := by unfold Seed.cols;omega
  have q : (n+2)^4≤ptr j n := Nat.pow_le_pow_right (by omega) (by omega)
  have t : 5*Seed.cols r n+2≤ptr j n := by
    have d : 15*n+2≤(n+2)^4 := by
      nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4)]
    omega
  have lk : keybase r n+8*(n+r+r)≤Seed.limit r n := tape_low r n
  have h : Seed.cols r n=n+r+r := by unfold Seed.cols;omega
  refine ⟨t,by change _≤2*ptr j n;omega,fit,?_⟩
  have inc : 2^(Radix.baseBits (Seed.cols r n)) ≤ (n+2)^2 := by
    refine (Radix.base_le (by omega : 0<Seed.cols r n)).trans ?_
    nlinarith
  have high : 2^(Radix.baseBits (Seed.cols r n)*8)<2^b := by
    rw [pow_mul]
    have st := Nat.pow_le_pow_left inc 8
    rw [←pow_mul (n+2) 2 8] at st
    have f : ptr j n<2^b := by change 4*ptr j n<2^b at fit;omega
    exact st.trans_lt ((Nat.pow_le_pow_right (by omega : 0<n+2) z).trans_lt f)
  by_contra! bad
  exact (not_le.mpr high) (Nat.pow_le_pow_right (by decide) bad.le)

structure Ranked (P : Engines e η g h) (orig : State b) (H : ℕ) (hb : 2^H≤b)
    (z : Solver.Phase m) (B : Twin.Book F r n) (perm ord : Shift r n) (t : State b) : Prop where
  primal : Cold.Primal P (PlaceFixed.layout P r n H perm) B t H hb
  empty : B.Empty
  aligned : Official B z
  data : Values m t
  stamp : Stamp z
  keys : Edit.Initial z t (keybase r n) (fun _ => false)
  forward : ∀ x, Position.Forward t (place (slot P) n x) (ord x)
  ordered : ∀ x, order z.p x (ord x)
  pins : Twin.OuterPins.Image orig t (P.cell n)
  depth : t.reg 246=word b H
  lanes : t.reg 247=word b (2^H)

def command (P : Engines e η g h) (Q : ℕ) := Cmd.seq (Register.repair q (e 0).val)
  (.seq (both (slot P)) (Height.code Q))

noncomputable def allowance (P : Engines e η g h) (C Q r n : ℕ) (ρ : ℝ) :=
  Export.multiplier q (e 0).val C * L r * heavy r n ρ +
    ((2*price r n (slot P)+Height.clocks Q n:ℕ):ℝ)

theorem after_jump (J : Jumped P (PlaceFixed.layout P r n H perm) H hb u z es B s)
    (miss : u.Restart z cap es) (stamp : Stamp u)
    (ha : A.admissible d) (R : Range r n d b) (act : Active m)
    (fit : 4*ptr (slot P) n < 2^b) (D : Dyadic r n H ρ)
    (hC : b≤C*r) (pins : Twin.OuterPins.Image orig s (P.cell n))
    (ph : H=depth r n Q) (pow : r^(3*(Q+4))<2^b) :
    ∃ t k ord, Exec (command P Q) s k t ∧ (k:ℝ)≤allowance P C Q r n ρ ∧
      Ranked P orig H hb z B perm ord t ∧
      t.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧
      ∀ x : Word b, x.val<keybase r n → t.mem x=s.mem x := by
  have hr := D.pos
  have hn := D.width
  have hA : ptr (slot P) n<2^b := by omega
  obtain ⟨v,k,E,pricePaid,U,_,carry,_,deficit,low,_⟩ :=
    Export.dispatch J miss stamp ha R act hA D hC pins
  let Z := PlaceFixed.layout P r n H perm
  have room := U.packed.room
  have end₀ : stop Z q H+4 ≤ P.cell n := PlaceFixed.stops_before_spill P room.old
    (D.lanes.trans (by omega)) perm
  have lim : Seed.limit r n≤stop Z q H := (Nat.le_add_right _ _).trans room.slots_low
  have hP : P.cell n≤ptr (slot P) n := Nat.pow_le_pow_right (by omega)
    (by unfold slot Twin.Engines.tier Twin.Engines.reserve;omega)
  have lowBound : Seed.limit r n<2^b := by omega
  have S := slab P hr hn (by omega) fit
  obtain ⟨dist,o,_⟩ := U.order
  have fresh := stamp.dark miss
  have time : z.q.top=2*(Seed.cols r n) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,_⟩ := miss
    rw [top,stamp.labels,Solver.length]
    unfold Seed.cols;omega
  have read (x : Bool) : Read z.p n x v := by
    have R := ColumnRank.resident (official ha U.aligned fresh) z.q.hl o
      (Seed.index r n) U.aligned.tags (fun i j => (z.bound i j).trans_eq time) x
    rw [ColumnRank.ranks_length] at R
    exact R
  obtain ⟨w,ord,T,fw,ord',fr⟩ := twice U.packed.rows U.packed.cols S read
  have saved (a : Word b) (h : a.val<2*ptr (slot P) n) := fr a (.inl h)
  have G : n+2<2^b := by have h:=S.size;unfold Seed.cols at h;omega
  have small : 1<b := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (n:=2) (by decide) bad
    omega
  have base := S.size
  have fx : w.mem (word b 0)=word b r := by
    rw [saved _ (by rw [word_exact (by omega)];omega)];exact U.packed.rows
  have fy : w.mem (word b 1)=word b n := by
    rw [saved _ (by rw [word_exact (by omega)];omega)];exact U.packed.cols
  obtain ⟨t,F,mem,_,_,_,h₀,h₁⟩ := Height.exec fx fy pow G small
  have keep (a : Word b) (ha : a.val<2*ptr (slot P) n) := (congrFun mem a).trans (saved a ha)
  have first : (Z.data false).scan≤stop Z q H :=
    (room.scanOrder false).trans (room.revStop false)
  have rest : Cold.Primal P Z B t H hb :=
    (Cold.Primal.ofPresent U.packed).keep (fun a h => keep a ((h.trans_le first).trans_le (by omega)))
  have l₀ := tape_low r n
  have fw' (x : Bool) : Position.Forward t (place (slot P) n x) (ord x) := by
    intro i
    rw [mem]
    exact fw x i
  have high : P.cell n+4<2*ptr (slot P) n := by omega
  refine ⟨t,_,ord,.seq E (.seq T F),?_,⟨rest,U.empty,U.aligned,
    data_keep U.data lowBound (fun a h => keep a (by omega)),fresh,
    keep_initial fresh U.keys lowBound (fun a h => keep a (by omega)),
    fw',ord',carry.move (fun a _ h => keep a (by omega)) (by omega),
    by rwa [ph],by rwa [ph]⟩,?_,fun a h => (keep a (by omega)).trans (low a h)⟩
  · unfold allowance
    rw [Nat.cast_add]
    exact add_le_add pricePaid le_rfl
  · exact (keep _ (by rw [word_exact (by omega)];exact high)).trans deficit

end WMI.PivotCache.Rebase.Register.SortedStep
