import WMI.GXCompactPrepare

/-! # Native reprice with arbitrary actual finite ground and no rank assumption on its matrices -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

variable [DecidableEq E]

structure Repriced (P : Engines e η g h) (Z : TwinDual.Layout r n)
    (H : ℕ) (hb : 2^H≤b) (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)) (σ : E ≃ Fin (n+r))
    (z : Stage c E E) (B : Twin.Book F r n) (t : State b) : Prop where
  packed : Present P Z B t H hb
  empty : B.Empty
  aligned : Twin.Aligned π σ σ B z
  keys : Edit.Initial z t (keybase r n) (fun _ => false)
  order : ∃ d, Output z.p z.q.labels z.x z.y d t (keybase r n) ∧
    Sorted z.p z.q.labels z.x z.y d t (plan P r n b).limit
  pointer : t.reg 242 = word b (plan P r n b).limit
  count : t.reg 231 = word b (2*(n+r+r))
  price : t.reg 230 = word b (keybase r n)
  cleared : t.reg 141=word b 0
  flag : t.reg 170=word b 1

omit [DecidableEq E] in
theorem outputInitial {dist : V E r → ℕ}
    (H : Output u.p u.q.labels u.x u.y dist s (keybase r n)) :
    Edit.Initial u s (keybase r n) (fun _ => false) := by
  apply same_old (d:=dist)
  intro j w hw
  obtain ⟨hj,hj'⟩ := List.getElem?_eq_some_iff.mp hw
  subst w
  have hc := Rank.tape_at H ⟨j,hj⟩
  exact ⟨hc.price,hc.priority,hc.edited⟩

variable [DecidableEq F] [Fintype E]

theorem reprice (W : Resident P n u es f s)
    (I : Present P Z B s H hb) (R : Safe P Z b H) (labels : u.q.labels = List.ofFn σ.symm)
    (empty : B.Empty) (O : Twin.Aligned π σ σ B z)
    (zeroed : s.reg 141=word b 0) (flag : s.reg 170=word b 1)
    (miss : u.Restart z cap es) (panels : Columns.Images P u s n)
    (clock : u.ClockEnvelope u.q.labels.length) (small : u.Small M) (fit : 2*(M+1+5*r) < 2^b)
    (room : ∀ v m, 5*r+1+(Mate.distance c (Plate.costAt u es false)
      (Plate.costAt u es true) v m).toNat < 2^b) :
    ∃ k t, Exec (Form.controller q (e 0).val) s k t ∧
      k ≤ Form.debit q (e 0).val b (u,cap,es) ∧
      Controls s t ∧ FormFrame P r n s t ∧ Repriced P Z H hb π σ z B t := by
  obtain ⟨nd,S,h,bits⟩ := fitsHere R labels
  have len : u.q.labels.length=n+r := by rw [labels,List.length_ofFn]
  obtain ⟨k,t,run,fee,ctl,fr,price,count,ptr,words,_,rank⟩ :=
    Form.restart miss W h (panels nd S) bits clock small fit room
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
  have place := R.place
  have keys := tape_low r n
  have seed : Seed.limit r n ≤ P.cell n :=
    (Nat.le_add_right _ _).trans (I.room.slots_low.trans place)
  have addr : 1 < keybase r n := by
    unfold keybase First.layout;dsimp
    have := R.room.old.pos
    have := R.room.old.rank
    omega
  have packed := keep_price (t:=t) I (fun w hw hi =>
    hold _ (.inl (by unfold space;omega)) (by omega))
  exact ⟨_,_,run,fee,ctl,hold,packed,empty,O,outputInitial words,
    ⟨_,words,rank⟩,ptr,count,price,(ctl _ (by decide)).trans zeroed,
    (ctl _ (by decide)).trans flag⟩

end WMI.PivotCache.Rebase.Register.Generic
