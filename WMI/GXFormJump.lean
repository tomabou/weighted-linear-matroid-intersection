import WMI.GXFormWidth

/-! # A fixed restart at the addresses of the committed dual bank -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

def plan (P : Engines e η g h) (r n b : ℕ) : Rack.Layout :=
  ⟨n+r,r,b,q,space P r n⟩

def Support (P : Engines e η g h) (u : Solver.Phase m) (s : State b) : Prop :=
  ∀ nd (S : Physical.Space u.q.labels.length r b),
    Form.Panels (u.book nd S) q (space P r n) (Packed.Image.codec e) s

structure Repriced (P : Engines e η g h) (Z : TwinDual.Layout r n) (H : ℕ) (hb : 2^H≤b)
    (z : Solver.Phase m) (B : Twin.Book F r n) (t : State b) : Prop where
  packed : Present P Z B t H hb
  empty : B.Empty
  aligned : Official B z
  data : Values m t
  digit : Twin.Spill.Parked t P.reserve n (word b i)
  old : t.mem (word b (P.cell n+4))=word b z.state.deficit
  keys : Edit.Initial z t (keybase r n) (fun _ => false)
  order : ∃ d, Output z.p z.q.labels z.x z.y d t (keybase r n) ∧
    Sorted z.p z.q.labels z.x z.y d t (plan P r n b).limit
  pointer : t.reg 242 = word b (plan P r n b).limit
  count : t.reg 231 = word b (2*(n+r+r))
  price : t.reg 230 = word b (keybase r n)
  cleared : t.reg 141=word b 0
  flag : t.reg 170=word b 1

def FormFrame (P : Engines e η g h) (r n : ℕ) (s t : State b) :=
  ∀ w, (w.val < space P r n ∨ (plan P r n b).stop ≤ w.val) →
    (w.val < keybase r n ∨ keybase r n+8*(n+r+r) ≤ w.val) → t.mem w=s.mem w

theorem FormFrame.low (fr : FormFrame P r n s t) (J : Jumped P Z H hb u z es B s)
    (place : stop Z q H ≤ P.cell n) :
    Present P Z B t H hb ∧ Values m t ∧
    Twin.Spill.Parked t P.reserve n (word b i) ∧
    t.mem (word b (P.cell n+4))=word b u.state.deficit := by
  have keys := tape_low r n
  have seed : Seed.limit r n ≤ P.cell n :=
    (Nat.le_add_right _ _).trans (J.packed.room.slots_low.trans place)
  have addr : 1 < keybase r n := by
    unfold keybase First.layout;dsimp
    have := J.packed.room.old.pos
    have := J.packed.room.old.rank
    omega
  have limit : P.cell n+4 < 2^b := by
    obtain ⟨_,R⟩ := J.base;have := R.limit;unfold space at this;omega
  refine ⟨keep_price J.packed ?_, data_keep J.data (by omega) ?_,?_,?_⟩
  · intro w hw hi
    exact fr _ (.inl (by unfold space;omega)) (by omega)
  · exact fun w hw => fr _ (.inl (by unfold space;omega)) (.inl hw)
  · change t.mem (word b (P.cell n))=_
    rw [fr _ (by rw [word_exact (by omega)];left;unfold space;omega)
      (by rw [word_exact (by omega)];omega)]
    exact J.digit
  · rw [fr _ (by rw [word_exact limit];left;unfold space;omega)
      (by rw [word_exact limit];omega)]
    exact J.old

theorem Jumped.geometry (J : Jumped P Z H hb u z es B s)
    (stamp : Stamp u) (fit : ptr (P.tier (q+16)) n < 2^b) :
    ∃ (nd : u.q.labels.Nodup) (S : Physical.Space u.q.labels.length r b),
      Form.Fits (u.book nd S) q (space P r n) (e 0).val ∧
      Radix.baseBits (2*(u.q.labels.length+r))*8 ≤ b := by
  have len : u.q.labels.length=n+r := by rw [stamp.labels,Solver.length]
  have nd : u.q.labels.Nodup := by rw [stamp.labels];exact inventory n r
  have high : (plan P r n b).stop < 2^b :=
    (Rack.before_tier P J.packed.room.old ((Nat.two_pow_pos H).trans_le hb)).trans fit
  have arena : (plan P r n b).base+4*Physical.width u.q.labels.length r b < 2^b := by
    rw [len]
    change (plan P r n b).time < _
    unfold Rack.Layout.stop Rack.Layout.limit at high
    omega
  let S : Physical.Space u.q.labels.length r b :=
    ⟨(plan P r n b).base,(Nat.two_pow_pos H).trans_le hb,arena⟩
  have Eq : Form.rack (u.book nd S) q (space P r n) = plan P r n b := by
    change Rack.Layout.mk u.q.labels.length r b q (space P r n) = _
    rw [len];rfl
  obtain ⟨width,digits⟩ := form_width J.packed.room.old fit
  refine ⟨nd,S,⟨width,?_,(e 0).isLt,by rw [Eq];rfl,by rw [Eq];exact high⟩,?_⟩
  · change r ≤ u.q.labels.length;omega
  · rw [len];exact digits

variable [DecidableEq F]

theorem Jumped.reprice (J : Jumped P Z H hb u z es B s)
    (ha : A.admissible d) (R : Range r n d b) (act : Active m) (stamp : Stamp u)
    (fit : ptr (P.tier (q+16)) n < 2^b) (place : stop Z q H ≤ P.cell n)
    (miss : u.Restart z cap es) (panels : Support P u s) :
    ∃ k t, Exec (Form.controller q (e 0).val) s k t ∧
      k ≤ Form.debit q (e 0).val b (u,cap,es) ∧
      Controls s t ∧ FormFrame P r n s t ∧ Repriced P Z H hb z B t := by
  obtain ⟨nd,S,h,bits⟩ := J.geometry stamp fit
  obtain ⟨f,W⟩ := J.setup stamp
  obtain ⟨bound,small,clock⟩ := stamp.visits ha.1 R act
  have len : u.q.labels.length=n+r := by rw [stamp.labels,Solver.length]
  obtain ⟨k,t,run,fee,ctl,fr,price,count,ptr,words,_,rank⟩ :=
    Form.restart miss W h (panels nd S) bits clock small bound (mate_range ha R act stamp es)
  have Eq : Form.rack (u.book nd S) q (space P r n) = plan P r n b := by
    change Rack.Layout.mk u.q.labels.length r b q (space P r n) = _
    rw [len];rfl
  rw [h.limit,Eq] at ptr rank
  rw [len] at count
  have hold : FormFrame P r n s t := by
    intro w jj hh
    apply fr
    · rw [Eq];exact jj
    · change _ ∨ keybase r n+8*(u.q.labels.length+r) ≤ _
      rw [len];exact hh
  obtain ⟨packed,data,digit,old⟩ := hold.low J place
  refine ⟨_,_,run,fee,ctl,hold,packed,J.empty,J.after,data,digit,?_,initial_of_output words,
    ⟨_,words,rank⟩,ptr,count,price,(ctl _ (by decide)).trans J.cleared,
    (ctl _ (by decide)).trans J.flag⟩
  rw [miss.effects.1]
  exact old

end WMI.PivotCache.Rebase.Register
