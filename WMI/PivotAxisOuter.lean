import WMI.PivotAxisLoop
import WMI.PivotResidentOuter
import WMI.PivotRebaseDetect

/-! # Native scale adapter with the frozen target image
The code is a single command.  Its hypotheses concern pre-scale entry,
real probe construction, rank sorting and the dimension-dependent tariff.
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

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

variable {ρ σ : ℝ} {ha : A.admissible d} {make : Cmd}

abbrev Bound (P : Engines e η g h) (r n H y j : ℕ) (K R ρ σ : ℝ) :=
  ScaleLoop.Rates r (n+r) (admin P r n y j) K (unitFee P r n H)
    (fullFee P r n H) (fixedFee P r n H y j R) ρ σ

def solve (C : Calls) (P : Engines e η g h) (y j : ℕ) :=
  Cmd.seq (activate P y j .boot) (program C P y j)

theorem headroom (hr : 0<r) (n : ℕ) (hρ : 0≤ρ) :
    heavy r n ρ≤r*light r (n+r) ρ ∧ r*light r n ρ≤r*light r (n+r) ρ := by
  have hn : (n:ℝ)≤((n+r:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n r
  have h₁ : (1:ℝ)≤r := by exact_mod_cast hr
  have h₂ := Real.one_le_sqrt.mpr h₁
  have hi : r*light r n ρ ≤ r*light r (n+r) ρ := by unfold light;gcongr
  refine ⟨le_trans ?_ hi,hi⟩
  have a := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) n)
  have b := mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(r:ℝ)*n*ρ)
  unfold heavy light
  linarith only [a,b]

theorem Clients.digit (D : Clients G C hb y j K R)
    (V : Bound P r n H y j K R ρ σ)
    (bootCost : (activateFee P r n H y j .boot:ℝ) ≤ σ*heavy r n ρ)
    (start : Primed G orig hb (Rebase.initial m) B perm s)
    (counter : orig.reg 190=word b i) :
    ∃ W out v ticks, ∃ rd : Round m,
      Exec (solve C P y j) s ticks v ∧
      Result P orig hb W out v rd ∧
      ((ticks+1:ℕ):ℝ)+2*(σ*(r*light r (n+r) ρ)) ≤ 102*L r*σ*ledger rd.buffers ρ ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  obtain ⟨t,l,startRun,hcost,X,IX,kept⟩ := install D.input D.phase D.spatial D.untouched D.bootText start counter j
  have read (x : Word b) (hx : x.val<keybase r n) : t.mem x=s.mem x :=
    kept x (hx.trans_le ((Nat.le_add_right _ _).trans
      ((tape_low r n).trans (Nat.le_add_right _ _))))
  have begin₀ : Circuit G orig s hb y j (Rebase.initial m) 0 t :=
    ⟨B,perm,X,IX,start.base.empty,read⟩
  obtain ⟨xs,z,full,invoice,paid,v,ticks,run,_,⟨W,out,post,low⟩,bill⟩ :=
    (D.local_service orig s).execute (hl:=Solver.cover) (cut:=0) V begin₀ D.text
  let rd : Round m := ⟨invoice.steps,invoice.paths,invoice.aligned,invoice.buffers⟩
  have finish : rd.finish=Solver.close m z full := Solver.endpoint paid
  have active := post.current.advance D.input.1 D.phase full
  refine ⟨W,out,v,l+ticks,rd,.seq startRun run,⟨⟨z,full,post,finish⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [finish]
    exact post.sheet.close full
  · rwa [finish]
  · rw [finish]
    exact active.room D.input D.bounds
  · rw [finish]
    exact Rebase.Export.maps full post.map
  · have c : (l:ℝ) ≤ σ*heavy r n ρ := le_trans (by exact_mod_cast (Nat.le_of_succ_le hcost)) bootCost
    have x := c.trans (mul_le_mul_of_nonneg_left (headroom D.input.1 n V.pos).1 V.mult)
    change ((ticks+1:ℕ):ℝ)+3*(σ*(r*light r (n+r) ρ))≤102*L r*σ*ledger rd.buffers ρ at bill
    push_cast at bill ⊢
    linarith only [bill,x]
  · exact low

def kernelCode (make : Cmd) (C : Calls) (P : Engines e η g h) (y j : ℕ) :=
  Cmd.seq make (.seq (solve C P y j) (postlude P))

structure Adapter (P : Engines e η g h) (ha : A.admissible d) (hb : 2^H≤b)
    (make : Cmd) (C : Calls) (y j : ℕ) (K R ρ σ : ℝ) where
  area : Slots.base r n+10*r<2^b
  size : 1<b
  cell : P.cell n<2^b
  rates : Bound P r n H y j K R ρ σ
  bootCost : (activateFee P r n H y j .boot:ℝ) ≤ σ*heavy r n ρ
  exportCost : (fee P r n:ℝ) ≤ σ*heavy r n ρ
  site : ∀ {i}, (m : Match A d (i+1)) → Directory P m b H
  services : ∀ {i} {m : Match A d (i+1)}, Active m → Clients (site m) C hb y j K R
  enter : ∀ {i} {m : Match A d (i+1)} {s : State b}, Supply P ha hb m s → Detect.Head s r n d →
    (s.reg 190).val=i →
    ∃ B perm t k, Exec make s k t ∧ (k:ℝ) ≤ σ*(r*light r n ρ) ∧
      Primed (site m) s hb (Rebase.initial m) B perm t

theorem framed_zero (fr : ∀ x : Word b, Rebase.Export.protectedWord r n x.val → t.mem x=s.mem x)
    (_h : 1<b) : t.mem (word b 0)=s.mem (word b 0) := by
  apply fr
  left
  rw [word_exact (Nat.two_pow_pos b)]
  change 0<WMI.Cold.scratch r n+(n+r)+(n+r)
  unfold WMI.Cold.scratch WMI.Cold.right WMI.Cold.left;omega

theorem framed_one (fr : ∀ x : Word b, Rebase.Export.protectedWord r n x.val → t.mem x=s.mem x)
    (h : 1<b) : t.mem (word b 1)=s.mem (word b 1) := by
  apply fr
  left
  rw [word_exact (h.trans Nat.lt_two_pow_self)]
  change 1<WMI.Cold.scratch r n+(n+r)+(n+r)
  unfold WMI.Cold.scratch WMI.Cold.right WMI.Cold.left;omega

theorem Adapter.step (W : Adapter P ha hb make C y j K R ρ σ)
    (U : Supply P ha hb m s) (dim : Detect.Head s r n d) (ctr : (s.reg 190).val=i) :
    ∃ t k, ∃ rd : Round m,
      Exec (kernelCode make C P y j) s k t ∧
      Kept s t ∧ Outer.Posted t i rd.finish ∧ Returned P hb rd.finish t ∧
      t.mem (word b 0)=word b r ∧ Header t n ∧
      ((k+1:ℕ):ℝ) ≤ (102*L r)*σ*ledger rd.buffers ρ := by
  obtain ⟨B,perm,a,k,load,setup,pre⟩ := W.enter U dim ctr
  have hi : s.reg 190=word b i := by rw [←ctr,word_round]
  obtain ⟨T,out,v,l,rd,run,state,bill,_⟩ := (W.services U.active).digit W.rates W.bootCost pre hi
  obtain ⟨t,done,kept,posted,fr⟩ := state.postlude ctr W.size W.cell
  refine ⟨t,_,rd,.seq load (.seq run done),kept,posted,
    .last state U.active (fun x h => fr _ (.inr (.inr h))),?_,?_,?_⟩
  · obtain ⟨z,full,X,_⟩ := state.exit
    have a := framed_zero fr W.size
    exact a.trans X.packed.rows
  · obtain ⟨z,full,X,_⟩ := state.exit
    have a := framed_one fr W.size
    exact a.trans X.packed.cols
  obtain ⟨heavy',light'⟩ := headroom ha.1 n W.rates.pos
  have ini := setup.trans (mul_le_mul_of_nonneg_left light' W.rates.mult)
  have endFee := W.exportCost.trans (mul_le_mul_of_nonneg_left heavy' W.rates.mult)
  push_cast at bill ⊢
  linarith only [ini,endFee,bill]

noncomputable def Adapter.kernel {lanes : ℝ}
    (W : Adapter P ha hb make C y j K R ((r:ℝ)^η/lanes) σ) :
    Outer.Kernel (fun x => e x) ha b (kernelCode make C P y j) η lanes ((102*L r)*σ) where
  Ready m s := Supply P ha hb m s ∧ Detect.Head s r n d
  Closed m s := Returned P hb m s ∧ s.mem (word b 0)=word b r ∧ Header s n
  first := by
    intro s t H _ _ mem
    have raw := Search.SeedRAM.ColdStart.retain (t:=t) H.raw W.area (fun x _ => congrFun mem x)
    have room := W.area
    unfold Slots.base at room
    exact ⟨.first raw,Detect.of_raw raw ha.1 (by omega)⟩
  resume := by
    intro i m s t H _ _ fresh
    have room := W.area
    unfold Slots.base at room
    exact ⟨H.1.next fresh,Detect.reset fresh ha.1 H.2.1 H.2.2 (by omega)⟩
  executeScale := by
    intro i m s U ctr
    obtain ⟨t,k,rd,run,kept,posted,closed,rows,cols,bill⟩ := W.step U.1 U.2 ctr
    refine ⟨t,k,rd,run,by rw [kept.1,ctr],posted,⟨closed,rows,cols⟩,?_⟩
    exact le_trans (by exact_mod_cast Nat.le_succ k) bill

end Axis
end WMI.PivotCache.Rebase.Register
