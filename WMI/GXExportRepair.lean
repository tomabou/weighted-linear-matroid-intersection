import WMI.GXExportRun
import WMI.GXExportLaunch
import WMI.GXExportKeep

/-! # A fixed physical restart with no assumed panel images -/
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

variable [DecidableEq F]

def repair (q off : ℕ) := Cmd.seq (Export.prepare q) (.seq (Export.main q) (Form.controller q off))
def repairFee (q off b H : ℕ) (u : Solver.Phase m) (cap : ℕ) (es : List Event) :=
  Export.prepFee q b r n + (Export.leftTicks q r n H + Export.rightTicks q r n H +
    Form.debit q off b (u,cap,es))

theorem Jumped.repair (J : Jumped P Z H hb u z es B s)
    (ha : A.admissible d) (R : Range r n d b) (act : Active m) (stamp : Stamp u)
    (fit : ptr (P.tier (q+25)) n < 2^b) (place : stop Z q H ≤ P.cell n)
    (key : Z.keys=ptr 8 n) (miss : u.Restart z cap es) :
    ∃ k t, Exec (Register.repair q (e 0).val) s k t ∧
      k ≤ repairFee q (e 0).val b H u cap es ∧ Controls s t ∧
      (∀ j : Word b, j.val<space P r n →
       (j.val<keybase r n ∨ keybase r n+8*(n+r+r) ≤ j.val) → t.mem j=s.mem j) ∧
      Repriced P Z H hb z B t := by
  have safe : Export.Safe P Z b H := ⟨J.packed.room,place,fit,key⟩
  obtain ⟨v,l,init,setup,mem,ctl,pins,I⟩ := Export.launch J safe stamp
  obtain ⟨w,j,make,bound,frame,panels,regs⟩ :=
    Export.run safe pins I.packed I.empty I.before stamp
  have W := frame.keep safe I regs
  obtain ⟨k,t,go,fee,pass,hold,correct⟩ :=
    W.reprice ha R act stamp safe.width' place miss panels
  refine ⟨_,_,.seq init (.seq make go),Nat.add_le_add setup (Nat.add_le_add bound fee),
    fun i hi => (pass _ hi).trans ((regs.controls _ hi).trans (ctl _ hi)),?_,correct⟩
  intro x hx h
  exact (hold _ (.inl hx) h).trans ((frame.small safe _ hx).trans (congrFun mem _))


end WMI.PivotCache.Rebase.Register
