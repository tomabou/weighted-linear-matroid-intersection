import WMI.PivotRegisterBody

/-!
# Runtime trial shield and exact rejected-cap charge

r179 temporarily holds the physical right column map. The journal
reloads both inverse maps from the problem header after the probe.
The dynamic cap index is an output witness, not a loop argument.
-/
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

open WMI.Search.Cut

def shield (kd : ℕ) := Cmd.seq (block (Bank.position kd))
  (block [.alu .add 90 90 89,.alu .add 90 90 89,.load 179 90])

structure ArchiveStart (P : Engines e η g h) (Z : TwinDual.Layout r n) (s t : State b) : Prop where
  mem : t.mem=s.mem
  reg : ∀ i : Reg, 92 ≤ i.val → i≠179 → i≠185 → i≠203 → t.reg i=s.reg i
  left : t.reg 178=word b (SlotsInit.inv false r n)
  right : t.reg 179=word b (Z.data true).map
  mask : t.reg 167=word b (P.cell n+5)

theorem shielded (W : Ready P Z H hb y j u B s) (addr : Z.keys=Bank.ptr kd n) :
    ∃ t, Exec (shield kd) s (kd+9) t ∧ ArchiveStart P Z s t := by
  let v := execute (position kd) s
  have hd := W.packed.cols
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
    (keep 178 (by decide) (by decide) (by decide) (by decide)).trans W.live.pins.lhs,?_,
    (keep 167 (by decide) (by decide) (by decide) (by decide)).trans W.live.pins.mask⟩
  change v.mem (Bin.eval .add (Bin.eval .add (v.reg 90) (v.reg 89)) (v.reg 89))=_
  rw [pos]
  change v.mem=s.mem at mem
  rw [mem]
  exact (W.packed.keys true).1

variable [DecidableEq F] {J : Trials.Job} {setup left right : Cmd}

def online (kd : ℕ) (setup left right : Cmd) :=
  Cmd.seq (shield kd) (Stage.probe setup left right)

theorem launch (W : Ready P Z H hb y j u B s) (R : ArchiveStart P Z s t)
    (rank : J.r=r) (size : J.n=u.q.labels.length)
    (timestamp : J.top=u.q.liveTop (s.reg 141).val)
    (hdr : J.header=ptr y n+3*r) (queue : J.queue=ptr j n)
    (low : J.header+5 ≤ J.base) (head : J.base ≤ J.beginAt 1) (order : Monotone J.beginAt)
    (space : ∀ h, 0<h → h≤J.r → J.beginAt h≤J.output h ∧
      J.output h+2*(answer (u.liveEntry (s.reg 141).val).tape).length≤J.queue)
    (high : J.queue+(answer (u.liveEntry (s.reg 141).val).tape).length<2^b)
    (stage : ∀ v : State b, Trials.Archive J v (ptr y n) (u.q.active (s.reg 141).val) →
      (∀ x : Word b, x.val<ptr y n ∨ J.base≤x.val → v.mem x=s.mem x) →
      v.reg 178=word b (SlotsInit.inv false r n) →
      v.reg 179=word b (Z.data true).map → v.reg 167=word b (P.cell n+5) →
      Trials.Setup setup left right J v u.q.graph (u.q.active (s.reg 141).val)) :
    Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n) (keybase r n) (ptr y n)
      J setup left right := by
  have L := W.live
  refine ⟨L.fit,L.tags,L.clock,?_,?_,rank,size,timestamp,by rw [rank,size];exact L.bound,L.width,
    ?_,?_,hdr.ge,low,head,order,space,high,?_⟩
  · constructor
    all_goals rw [R.reg _ (by decide) (by decide) (by decide) (by decide)]
    all_goals first | exact L.args.labels | exact L.args.rows | exact L.args.limit |
      exact L.args.low | exact L.args.dest | exact L.args.deficit | exact L.args.top |
      exact L.args.keys | exact L.args.cut
  · constructor
    · intro i hi;rw [R.mem];exact L.resident.basis i hi
    · intro i k hi hk;rw [R.mem];exact L.resident.left i k hi hk
  · rw [hdr];exact (R.reg 165 (by decide) (by decide) (by decide) (by decide)).trans L.pins.head
  · rw [queue];exact (R.reg 163 (by decide) (by decide) (by decide) (by decide)).trans L.pins.queue
  · intro v a mem pins
    rw [R.mem] at mem
    exact stage v a mem ((pins _ (by decide) (by decide)).trans R.left)
      ((pins _ (by decide) (by decide)).trans R.right) ((pins _ (by decide) (by decide)).trans R.mask)

theorem submit (W : Ready P Z H hb y j u B s)
    (G : Exec (shield kd) s (kd+9) t) (R : ArchiveStart P Z s t)
    (L : Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n) (keybase r n)
      (ptr y n) J setup left right) :
    let lo := (s.reg 141).val
    let e := u.liveEntry lo
    ∃ (D : Delivery (n:=n) P (online kd setup left right) s u) (a : ℕ),
      D.lo=lo ∧ D.first=ptr y n ∧ D.queue=J.queue ∧ Reserved D Z H ∧
      D.budget=kd+9+(22*(r-lo)+29+Trials.spent J (a+1)) ∧ a≤r.log2+1 ∧
      e.accepted r u.q.labels.length=capAt r a ∧ (∀ j<a, 2^j<r) := by
  intro lo trial
  obtain ⟨w,cpu,a,run,tax,depth,cap,prev,inp,out,stamp,fr⟩ :=
    L.produce W.packed.room.old.pos W.live.cursor
  have low := W.position.array
  let D : Delivery (n:=n) P (online kd setup left right) s u :=
    ⟨lo,ptr y n,J.output (trial.accepted r u.q.labels.length),J.queue,
      kd+9+(22*(r-lo)+29+Trials.spent J (a+1)),W.live.cursor,by omega,out,
      w,_,.seq G run,Nat.add_le_add_left tax _,inp,stamp,
      fun x h => (fr _ h).trans (congrFun R.mem _)⟩
  exact ⟨D,a,rfl,rfl,rfl,⟨W.position.order,low⟩,rfl,depth,cap,prev⟩

end WMI.PivotCache.Rebase.Register
