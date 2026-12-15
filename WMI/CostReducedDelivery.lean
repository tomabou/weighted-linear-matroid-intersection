import WMI.CostReducedRegisterGeneric
import WMI.PivotRegisterArchive
import WMI.CostReducedPeriod

/-! Generic archive shield and the real geometrically charged native
search delivery on an arbitrary GX label type. No guessed cap or
preloaded parser tape is passed through the interface. -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase.Register WMI.Search.Cut
noncomputable section
variable {E F : Type} [Field F] {b r n q g h H kd y : ℕ}
  {s t : State b} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u : Stage c E E}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {B : Twin.Book F r n}
  {Z : TwinDual.Layout r n} {hb : 2^H≤b}

theorem shielded (W : Present P Z B s H hb) (addr : Z.keys=Bank.ptr kd n)
    (lhs : s.reg 178=word b (SlotsInit.inv false r n)) (active : s.reg 167=word b (P.cell n+5)) :
    ∃ t, Exec (shield kd) s (kd+9) t ∧ ArchiveStart P Z s t := by
  let v := execute (position kd) s
  have hd := W.cols
  obtain ⟨a,mem,regs⟩ := position_exec kd (show Header s n from hd)
  have pos : Bin.eval .add (Bin.eval .add (v.reg 90) (v.reg 89)) (v.reg 89)=word b (Z.keys+2) := by
    change Bank.At v (ptr kd n) at a
    rw [a.2,a.1,wAdd,wAdd,addr]
  let ops : List Op := [.alu .add 90 90 89,.alu .add 90 90 89,.load 179 90]
  let t := execute ops v
  have cmd := block_exec (position kd) s
  have len : (position kd).length=kd+6 := by
    simp only [position,List.length_append,AspectGate.power_length,show Bank.move.length=4 from rfl,
      List.length_cons,List.length_nil]
    omega
  rw [len] at cmd
  have keep (i : Reg) (lo : 92 ≤ i.val) (x : i≠179) (a : i≠185) (c : i≠203) :
      t.reg i=s.reg i := by
    have n₀ : i≠89 := by intro h;subst i;exact (by decide : ¬92≤(89 : Reg).val) lo
    have n₁ : i≠90 := by intro h;subst i;exact (by decide : ¬92≤(90 : Reg).val) lo
    let w := v.put 90 (Bin.eval .add (v.reg 90) (v.reg 89))
    let z := w.put 90 (Bin.eval .add (w.reg 90) (w.reg 89))
    exact (State.put_ne z (z.mem (z.reg 90)) x).trans
      ((State.put_ne w (Bin.eval .add (w.reg 90) (w.reg 89)) n₁).trans
       ((State.put_ne v (Bin.eval .add (v.reg 90) (v.reg 89)) n₁).trans (regs _ n₀ n₁ a c)))
  have run : Exec (shield kd) s (kd+6+3) t := .seq cmd (block_exec ops v)
  refine ⟨t,run,mem,keep,
    (keep 178 (by decide) (by decide) (by decide) (by decide)).trans lhs,?_,
    (keep 167 (by decide) (by decide) (by decide) (by decide)).trans active⟩
  change v.mem (Bin.eval .add (Bin.eval .add (v.reg 90) (v.reg 89)) (v.reg 89))=_
  rw [pos]
  change v.mem=s.mem at mem
  rw [mem]
  exact (W.keys true).1

variable [DecidableEq F] [DecidableEq E] {J : Trials.Job} {setup left right : Cmd}

theorem submit (W : Present P Z B s H hb) (cur : u.q.Cursor (s.reg 141).val)
    (gap : stop Z q H≤P.cell n) (lease : P.cell n+5+(n+r+r)≤ptr y n)
    (G : Exec (shield kd) s (kd+9) t) (R : ArchiveStart P Z s t)
    (L : Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n) (keybase r n)
      (ptr y n) J setup left right) :
    let lo := (s.reg 141).val
    let e := u.liveEntry lo
    ∃ (D : Delivery (n:=n) P (online kd setup left right) s u) (a : ℕ),
      D.lo=lo ∧ D.first=ptr y n ∧ D.queue=J.queue ∧ WMI.PivotCache.TwinDual.Generic.Reserved D Z H ∧
      D.budget=kd+9+(22*(r-lo)+29+Trials.spent J (a+1)) ∧ a≤r.log2+1 ∧
      e.accepted r u.q.labels.length=capAt r a ∧ (∀ j<a, 2^j<r) := by
  intro lo trial
  obtain ⟨w,cpu,a,run,tax,depth,cap,prev,inp,out,stamp,fr⟩ :=
    L.produce W.room.old.pos cur
  let D : Delivery (n:=n) P (online kd setup left right) s u :=
    ⟨lo,ptr y n,J.output (trial.accepted r u.q.labels.length),J.queue,
      kd+9+(22*(r-lo)+29+Trials.spent J (a+1)),cur,by omega,out,
      w,_,.seq G run,Nat.add_le_add_left tax _,inp,stamp,
      fun x h => (fr _ h).trans (congrFun R.mem _)⟩
  exact ⟨D,a,rfl,rfl,rfl,⟨gap,lease⟩,rfl,depth,cap,prev⟩


end
end WMI.PivotCache.Rebase.Register.Generic
