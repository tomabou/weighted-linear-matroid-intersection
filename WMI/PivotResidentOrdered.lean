import WMI.PivotResidentFixed

/-! # Installing the rank tapes from a real Hungarian adjustment

Addressed exactly as the generated descriptors expect, both absolute order
tapes are read from the result of sorting the live keys.  No sorted index
or starting contents of a destination plane are input to this command. -/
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
set_option maxHeartbeats 1300000

variable {ord : Shift r n}
open WMI.PivotCache.TwinDual.Recode

structure Ordered (P : Engines e η g h) (orig : State b) (H : ℕ) (hb : 2^H≤b)
    (z : Solver.Phase m) (B : Twin.Book F r n) (ord : Shift r n) (t : State b) : Prop where
  primal : Cold.Primal P (PlaceFixed.layout P r n H ord) B t H hb
  empty : B.Empty
  aligned : Official B z
  data : Values m t
  stamp : Stamp z
  initial : ∃ f, Edit.Initial z t (keybase r n) f
  clock : z.q.top ≤ 2 * Seed.cols r n
  ordered : ∀ x, order z.p x (ord x)
  pins : Twin.OuterPins.Image orig t (P.cell n)
  depth : t.reg 246=word b H
  lanes : t.reg 247=word b (2^H)

def install (P : Engines e η g h) (Q : ℕ) := Cmd.seq (Place.fixedCode P) (Height.code Q)
def installFee (P : Engines e η g h) (Q H r n : ℕ) := Place.fixedFee P H r n + Height.clocks Q n

omit [DecidableEq F] in
theorem Ranked.install_exec
    (U : Ranked P orig H hb z B perm ord s)
    (hi : ptr (slot P+3) n<2^b) (hL : 2^H≤n+2)
    (ph : H=Register.depth r n Q) (pow : r^(3*(Q+4))<2^b)
    (clock : z.q.top ≤ 2 * Seed.cols r n) :
    ∃ t k, Exec (install P Q) s k t ∧ k ≤ installFee P Q H r n ∧
      Ordered P orig H hb z B ord t ∧
      t.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧
      ∀ x : Word b, x.val<keybase r n → t.mem x=s.mem x := by
  let Z := PlaceFixed.layout P r n H perm
  have R := U.primal.room
  have hr := R.old.pos
  have hn := R.old.rank
  have fit := wide P n (hr.trans_le hn) hi
  have near := headroom P n
  have lim : stop Z q H+4 ≤ P.cell n := PlaceFixed.stops_before_spill P R.old hL perm
  have low : Seed.limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
  have mid : SlotsInit.stop r n≤stop Z q H := R.slots_low
  have bound := tape_low r n
  obtain ⟨v,k,run,fee,I,keep⟩ := fixed U.primal U.empty hL (show stop Z q H≤P.cell n by omega) hi U.lanes U.depth U.forward
  have G : n+2<2^b := by omega
  have small : 1<b := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (n:=2) (by decide) bad
    omega
  obtain ⟨t,F,mem,_,_,_,h₀,h₁⟩ := Height.exec I.rows I.cols pow G small
  have rest : Cold.Primal P (PlaceFixed.layout P r n H ord) B t H hb :=
    I.keep (fun a _ => congrFun mem a)
  have old (a : Word b) (ha : a.val<Seed.limit r n) : t.mem a=s.mem a :=
    (congrFun mem a).trans (keep _ (.inl (ha.trans_le low)))
  have saved (a : Word b) (l : P.cell n-2≤a.val) (h : a.val≤P.cell n+4) : t.mem a=s.mem a :=
    (congrFun mem a).trans (keep _ (.inr ⟨(show stop Z q H≤a.val by omega),by omega⟩))
  have h : Seed.limit r n<2^b := by omega
  refine ⟨t,_,.seq run F,Nat.add_le_add_right fee _,
    ⟨rest,U.empty,U.aligned,data_keep U.data h (fun x hx => old _ (by omega)),U.stamp,⟨_,keep_initial U.stamp U.keys h old⟩,
      clock,U.ordered,U.pins.move (fun x a b => saved x a (by omega)) (by omega),
      by rwa [ph],by rwa [ph]⟩,?_,fun a h => old a (by omega)⟩
  have hi := word_exact (b:=b) (show P.cell n+4<2^b by omega)
  exact saved _ (by omega) hi.le

def update (P : Engines e η g h) (Q : ℕ) := Cmd.seq (command P Q) (install P Q)

noncomputable def updateFee (P : Engines e η g h) (C Q H r n : ℕ) (ρ : ℝ) :=
  allowance P C Q r n ρ + installFee P Q H r n

theorem updated (J : Jumped P (PlaceFixed.layout P r n H perm) H hb u z es B s)
    (miss : u.Restart z cap es) (stamp : Stamp u)
    (ha : A.admissible d) (R : Range r n d b) (act : Active m)
    (hi : ptr (slot P+3) n<2^b) (D : Dyadic r n H ρ)
    (hC : b≤C*r) (pins : Twin.OuterPins.Image orig s (P.cell n))
    (ph : H=depth r n Q) (pow : r^(3*(Q+4))<2^b) :
    ∃ t k ord, Exec (update P Q) s k t ∧ (k:ℝ) ≤ updateFee P C Q H r n ρ ∧
      Ordered P orig H hb z B ord t ∧
      t.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧
      ∀ x : Word b, x.val<keybase r n → t.mem x=s.mem x := by
  obtain ⟨v,k,ord,T,fee,V,high,low⟩ := after_jump J miss stamp ha R act
    (wide P n (D.pos.trans_le D.width) hi) D hC pins ph pow
  have clk : z.q.top≤2*Seed.cols r n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,_⟩ := miss
    rw [top,stamp.labels,Solver.length]
    unfold Seed.cols;omega
  obtain ⟨t,j,H',paid,U,top',low'⟩ := V.install_exec hi (D.lanes.trans
    (D.width.trans (Nat.le_add_right _ _))) ph pow clk
  refine ⟨t,_,ord,.seq T H',?_,U,top'.trans high,fun x h => (low' x h).trans (low x h)⟩
  rw [Nat.cast_add]
  exact add_le_add fee (by exact_mod_cast paid)

end WMI.PivotCache.Rebase.Register.SortedStep
