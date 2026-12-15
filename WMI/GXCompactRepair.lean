import WMI.GXCompactReprice

/-! # The very same repair program runs on an arbitrary ordered ground -/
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

def outside (P : Engines e η g h) (r n : ℕ) (s t : State b) :=
  ∀ j : Word b, (j.val < space P r n ∨ ptr (P.tier (q+25)) n ≤ j.val) →
    (j.val < keybase r n ∨ keybase r n+8*(n+r+r) ≤ j.val) → t.mem j=s.mem j

variable [DecidableEq E] [DecidableEq F] [Fintype E]

def fee (q off b H n : ℕ) (u : Stage c E E) (cap : ℕ) (es : List Event) :=
  prepFee q b r n + (leftTicks q r n H + rightTicks q r n H +
    Form.debit q off b (u,cap,es))

theorem repair (W : Resident P n u es f s)
    (I : Present P Z B s H hb) (R : Safe P Z b H) (labels : u.q.labels = List.ofFn σ.symm)
    (empty : B.Empty) (before : Twin.Aligned π σ σ B u) (after : Twin.Aligned π σ σ B z)
    (zeroed : s.reg 141=word b 0) (flag : s.reg 170=word b 1)
    (miss : u.Restart z cap es) (clock : u.ClockEnvelope u.q.labels.length)
    (small : u.Small M) (fit : 2*(M+1+5*r) < 2^b)
    (room : ∀ v m, 5*r+1+(Mate.distance c (Plate.costAt u es false)
      (Plate.costAt u es true) v m).toNat < 2^b) :
    ∃ k t, Exec (Register.repair q (e 0).val) s k t ∧
      k ≤ fee q (e 0).val b H n u cap es ∧ Controls s t ∧ outside P r n s t ∧
      Repriced P Z H hb π σ z B t := by
  obtain ⟨v,l,init,setup,mem,ctl,pins,W₁⟩ := preload W I R labels
  have I₁ := keep_below (t:=v) I (fun x _ => congrFun mem x)
  obtain ⟨w,j,make,bound,frame,panels,regs⟩ :=
    Columns.activate R pins I₁ empty before labels
  have W₂ := retain W₁ R frame regs
  have low : stop Z q H ≤ space P r n :=
    R.place.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have I₂ := keep_below (t:=w) I₁ (fun _ hx => frame.small R _ (hx.trans_le low))
  have cur : w.reg 141=word b 0 :=
    (regs.controls _ (by decide)).trans ((ctl _ (by decide)).trans zeroed)
  have yes : w.reg 170=word b 1 :=
    (regs.controls _ (by decide)).trans ((ctl _ (by decide)).trans flag)
  obtain ⟨k,t,go,charged,pass,hold,correct⟩ :=
    reprice W₂ I₂ R labels empty after cur yes miss panels clock small fit room
  refine ⟨_,_,.seq init (.seq make go),Nat.add_le_add setup (Nat.add_le_add bound charged),
    fun i hi => (pass _ hi).trans ((regs.controls _ hi).trans (ctl _ hi)),?_,correct⟩
  have pos := (Nat.two_pow_pos H).trans_le hb
  have hi := high_cap P R.room.old pos
  have lo : (plan P r n b).stop < ptr (P.tier (q+25)) n :=
    (Rack.before_tier P R.room.old pos).trans_le
      (Nat.pow_le_pow_right (by omega) (by unfold Engines.tier;omega))
  intro x hx h
  exact (hold _ (by omega) h).trans
    ((frame _ (by have := R.before false;omega)).trans (congrFun mem _))

end WMI.PivotCache.Rebase.Register.Generic
