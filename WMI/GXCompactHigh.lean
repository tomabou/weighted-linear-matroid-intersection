import WMI.SearchDynamicWork

/-! # Width-derived high queue for compact instances -/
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

open WMI.Search.Cut
variable {ℓ N : ℕ} {reorder : Cmd} {Γ K A : ℝ} {hb₀ : 2^0≤b}
set_option maxHeartbeats 2600000


/-- The capacity must scale with the original word width, even if
only constantly many elements survive the pricing reduction. -/
def highQueue (b : ℕ) := 2^(b-1)-1

def queueLift : List Op :=
  [.lit 89 1,.lit 163 0,.alu .sub 163 163 89,.alu .shr 163 163 89]

def QueueStart (P : Engines e η g h) (Z : TwinDual.Layout r n) (s t : State b) :=
  ∃ v, ArchiveStart P Z s v ∧ t=execute queueLift v

def highProbe (setup left right : Cmd) :=
  Cmd.seq (shield 8) (.seq (block queueLift) (Stage.probe setup left right))

theorem lift_value (s : State b) (wide : 1<b) :
    (execute queueLift s).reg 163=word b (highQueue b) := by
  have M : Bin.eval .sub (word b 0) (word b 1)=word b (2^b-1) := by
    rw [Bin.eval,word_exact (by positivity : 0<2^b),word_exact (Nat.one_lt_two_pow (by omega)),Nat.zero_add]
  change Bin.eval .shr (Bin.eval .sub (word b 0) (word b 1)) (word b 1)=_
  have hp : 2^b-1<2^b := by have := Nat.two_pow_pos b;omega
  rw [M,Bin.eval,word_exact (Nat.one_lt_two_pow (by omega)),ite_eq_left wide,word_exact hp,
    Nat.shiftRight_eq_div_pow,Nat.pow_one]
  congr 1
  unfold highQueue
  have E : 2^b=2^(b-1)*2 := by rw [←Nat.pow_succ,show (b-1).succ=b by omega]
  have := Nat.two_pow_pos (b-1)
  omega

theorem lift_saved (s : State b) (j : Reg) (lo : 92≤j.val) (ne : j≠163) :
    (execute queueLift s).reg j=s.reg j := by
  have low : j≠89 := by rintro rfl;exact (by decide : ¬92≤(89:Reg).val) lo
  simp [queueLift,Op.exec,State.put,ne,low]

theorem QueueStart.aligned (A : QueueStart P Z s t) :
    ArchiveStart P Z (execute queueLift s) t := by
  obtain ⟨v,O,rfl⟩ := A
  refine ⟨O.mem,?_,O.left,O.right,O.mask⟩
  intro i hi a c d
  by_cases h : i=163
  · subst i;rfl
  rw [lift_saved _ i hi h,lift_saved _ i hi h]
  exact O.reg i hi a c d

theorem QueueStart.queue (A : QueueStart P Z s t) (wide : 1<b) :
    t.reg 163=word b (highQueue b) := by
  obtain ⟨v,_,rfl⟩ := A
  exact lift_value _ wide

variable [DecidableEq E] [DecidableEq F] {setup left right : Cmd}

def HighWork (P : Engines e η g h) (Z : TwinDual.Layout r n) (u : Stage c E E)
    (s : State b) (setup left right : Cmd) (y : ℕ) (K : ℝ) : Prop :=
  ∀ t, QueueStart P Z s t →
    ∃ J : Trials.Job, Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n)
      (keybase r n) (ptr y n) J setup left right ∧
    ∀ a, a≤r.log2+1 → (u.liveEntry (s.reg 141).val).accepted r u.q.labels.length=capAt r a →
      (∀ j<a,2^j<r) → 4+(Trials.spent J (a+1) : ℝ) ≤
        K * Real.sqrt ((u.liveEntry (s.reg 141).val).accepted r u.q.labels.length : ℝ)

theorem high_from_caps (hr : 0<r) (K₀ : 0≤K)
    (work : ∀ t, QueueStart P Z s t →
      ∃ J : Trials.Job, Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n)
        (keybase r n) (ptr y n) J setup left right ∧
      ∀ i, 0 < i → i ≤ r → (Trials.per J i:ℝ)≤K*Real.sqrt i) :
    HighWork P Z u s setup left right y (5*K+4) := by
  intro t A
  obtain ⟨J,L,all⟩ := work t A
  refine ⟨J,L,?_⟩
  intro a _ cap prev
  rw [cap,←L.rank]
  have charge := Trials.spend_geometric K₀
    (fun h pos le=>all h pos (le.trans_eq L.rank)) (L.rank.symm ▸ hr)
    (fun j hj=>(prev j hj).trans_eq L.rank.symm)
  have one : (1:ℝ)≤Real.sqrt (capAt J.r a) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (show 1≤capAt J.r a from le_min (Nat.two_pow_pos _) (L.rank.symm ▸ hr))
  linarith only [one,charge]

theorem high_offer (U : Page P H hb π σ perm ℓ y j f u B s)
    (lease : P.cell n+5+(n+r+r)≤ptr y n) (lanes : 2^H≤n+2)
    (work : HighWork P (VBank.Z P r n H perm) u s setup left right y K)
    (entry : u.dispatch=some (cap,es)) :
    ∃ D : Delivery (n:=n) P (highProbe setup left right) s u,
      TwinDual.Generic.Reserved D (VBank.Z P r n H perm) H ∧
      TraceCost D y j (Resident.admin P r n y j) K := by
  have W := U.live.axes
  have addr := PlaceFixed.key_slot (H:=H) P perm
  have gap := (VBank.axes_top W.room lanes).trans ((Nat.le_add_right _ _).trans
    (VBank.top_cell P W.room.old))
  obtain ⟨t,go,tag⟩ := shielded W addr U.output.lhs U.output.mask
  obtain ⟨J,L,price⟩ := work (execute queueLift t) ⟨t,tag,rfl⟩
  obtain ⟨w,cpu,a,run,tax,bound,accept,failed,inp,out,stamp,fr⟩ :=
    L.produce W.room.old.pos U.cursor
  let D : Delivery (n:=n) P (highProbe setup left right) s u :=
    ⟨(s.reg 141).val,ptr y n,J.output ((u.liveEntry (s.reg 141).val).accepted r u.q.labels.length),J.queue,
      8+9+(4+(22*(r-(s.reg 141).val)+29+Trials.spent J (a+1))),U.cursor,by omega,out,
      w,_,.seq go (.seq (block_exec queueLift t) run),Nat.add_le_add_left (Nat.add_le_add_left tax _) _,
      inp,stamp,fun x h => (fr _ h).trans (congrFun tag.mem _)⟩
  have S : TwinDual.Generic.Reserved D (VBank.Z P r n H perm) H := ⟨gap,lease⟩
  have charge : D.budget=8+9+(4+(22*(r-(s.reg 141).val)+29+Trials.spent J (a+1))) := rfl
  have paid := price a bound accept failed
  have high := u.receipt_size entry W.room.old.pos
  rw [U.stamp.length] at high paid
  have len := (u.live_total W.room.old.pos D.cur entry).2.2
  have size : (answer (u.liveEntry D.lo).tape).length ≤ Stage.eventMax r (n+r) := by
    rw [len,List.length_append] at high
    omega
  have ok : sessionFee D y j ≤ overhead P.reserve 8 y j r n+4+Trials.spent J (a+1) := by
    unfold sessionFee TwinDual.Generic.parserFee TwinDual.Generic.preparationFee overhead
    omega
  have x := Nat.cast_le (α:=ℝ) |>.mpr ok
  refine ⟨D,S,rfl,?_⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at x
  unfold ScaleLoop.tariff Resident.admin
  linarith only [x,paid]

end WMI.PivotCache.Rebase.Register.Generic


