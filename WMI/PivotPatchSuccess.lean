import WMI.PivotRebaseEdit
import WMI.PivotPatchReplay

/-!
# One fixed branch for the exact successful numerical receipt

Starting with the journal and the old pair tape, the processor
recomputes the key addresses from the problem header, retires the
chronological returns and updates every changed membership in the
actual winning stack.  There is no rank-sized price scan on success.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace WMI.GX
open WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n d i g h y : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}
  {u : Solver.Phase m} {f : V (Solver.Ground n r) r → Bool}
  {B : Twin.Book F r n}


open WMI.Search WMI.RAM WMI.Packed.Walk WMI.PivotCache.Twin.Journal

namespace Resume


variable [DecidableEq F] {probe : Cmd} {cap : ℕ} {z : Solver.Phase m} {es : List Event}

def success (j : ℕ) := Cmd.seq (code j) Promote.patch

def Clean (t v : State b) (r n p count : ℕ) :=
  ∀ x : Word b, (x.val<keybase r n ∨ keybase r n+8*(n+r+r) ≤ x.val) →
    (x.val<p+2*count ∨ p+3*count≤x.val) → v.mem x=t.mem x

omit [DecidableEq F] in
theorem clean_protected {p c : ℕ} {v : State b} (ha : a.admissible d)
    (room : P.cell n < p) (high : p < 2^b) (H : Clean t v r n p c) :
    Twin.Loop.Protected P t v r n := by
  have sp := P.space ha.1 ha.2.1
  have low : keybase r n+8*(n+r+r) ≤ Seed.limit r n := by
    unfold keybase First.layout Seed.limit Seed.second Seed.first Slots.base;dsimp;omega
  have stop : Seed.limit r n ≤ P.stop r n := (Nat.le_add_right _ _).trans (P.arrays sp)
  have sep := (P.region 0 sp).1
  have start : 1<keybase r n := by have := ha.1;unfold keybase First.layout;dsimp;omega
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · exact H _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)
  · exact H _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)
  · intro x h₀ h₁
    have top := P.arrays sp
    exact H _ (by omega) (by omega)
  · intro x y h₀ h₁
    have l : Seed.limit r n ≤ ptr (side g h x) n := (Nat.le_add_right _ _).trans (sp.low x)
    have top := P.priority sp x
    exact H _ (by omega) (by omega)
  · exact H _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)

set_option maxHeartbeats 1600000 in
theorem patch (ha : a.admissible d) (R : Range r n d b) (step : Active m)
    (A : Edit.Aligned u.p u.q.labels) (S : Stamp u)
    (row : t.mem (word b 0)=word b r) (col : t.mem (word b 1)=word b n)
    (hit : u.Commit z cap es) (D : Delivery (n:=n) P probe s u)
    (K : Ticket D t) (lower : Lower s t r n)
    (I : Edit.Initial u s (keybase r n) f) :
    let live := answer (u.liveEntry D.lo).tape
    ∃ k v, Exec (success P.reserve) t k v ∧ k ≤ P.reserve+67+53*live.length ∧
      Edit.Initial z v (keybase r n) (Edit.flag u f live) ∧
      v.reg 226=word b z.q.top ∧ v.reg 141=t.reg 141 ∧ v.reg 170=word b 0 ∧
      v.reg 140=word b (n+r) ∧ v.reg 230=word b (keybase r n) ∧
      Ticket D v ∧ Clean t v r n D.tape live.length ∧ Twin.Loop.Protected P t v r n := by
  intro live
  obtain ⟨k,o,go,pay,clk,cur,_,pr,after,ticket,loc,len,tags,base⟩ :=
    raw ha R step A S row col hit.1 D K lower I
  have sp := P.space ha.1 ha.2.1
  have expo : 6 ≤ P.reserve := by have := sp.right;unfold Engines.reserve Bank.next;omega
  have low : keybase r n+8*(n+r+r) ≤ Seed.limit r n := by
    unfold keybase First.layout Seed.limit Seed.second Seed.first Slots.base;dsimp;omega
  have stop : Seed.limit r n ≤ P.stop r n := (Nat.le_add_right _ _).trans (P.arrays sp)
  have sep := (P.region 0 sp).1
  have gap := Kept.low K
  have high := Kept.high K
  have exactWidth : P.cell n<2^b := by omega
  have safe := (Stage.native_priority ha.1 ha.2.1 le_rfl expo
    (show (n+2)^P.reserve<2^b from exactWidth) S.clock hit.1).1
  have count : u.q.labels.length=n+r := by rw [S.labels,Solver.length]
  have hw : 11<2^b := by have := ha.1;omega
  have liveHigh : D.tape+3*live.length < 2^b := by
    obtain ⟨_,_,_,_,inp,_⟩ := D.run
    have L : D.tape+2*live.length ≤ D.queue := inp.low
    have H : D.queue+live.length < 2^b := inp.high
    omega
  obtain ⟨fit,small,_⟩ := (S.hit ha.1 hit).visits ha.1 R step
  obtain ⟨v,j,exec,cost,image,time,cursor,flag,labels,address,fr⟩ :=
    Promote.replay hit ha.1 D.cur A after small (by omega) (by omega) hw (by rw [count];omega)
      clk base (by rw [count];exact tags) loc (Kept.tape ticket) len liveHigh
  have clean : Clean t v r n D.tape live.length := by
    intro x hx hp
    exact (fr x (by rw [count];omega) hp).trans (pr x (by rw [count];omega))
  have protect := clean_protected (P:=P) ha (by omega) (by omega) clean
  refine ⟨_,v,.seq go exec,?_,image,time,cursor.trans cur,flag,labels.trans tags,
    address.trans base,?_,clean,protect⟩
  · dsimp only [live];omega
  · exact Kept.frame K (fun x l hi => clean x (by omega) (.inl hi))

end Resume
end WMI.PivotCache.Rebase
