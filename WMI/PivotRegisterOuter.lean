import WMI.PivotRegisterPost
import WMI.CostOuter

/-!
# Fixed controller inside the actual bit-scaling driver

`Adapter` has *local* obligations only. The work at the entrance of a
digit takes either the cold image or the real output of Reset, plus the
preceding numerical state in arbitrary final Step order. The low flags
and both matching tapes are always rebuilt by the same charged program.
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

variable {ρ σ : ℝ} {ha : A.admissible d} {make : Cmd}

def high (r n a : ℕ) := Slots.base r n+10*r≤a

/-- Retain the numerical and permutation banks at exit. The low tape
may already have been overwritten by the physical export or Reset. -/
inductive Returned (P : Engines e η g h) (hb : 2^H≤b) :
    {l : ℕ} → Match A d l → State b → Prop
  | last {i : ℕ} {old : Match A d (i+1)} {out : Shift r n} {B : Twin.Book F r n}
      {orig v t : State b} {rd : Round old}
      (done : Result P orig hb B out v rd) (oldActive : Active old)
      (frame : ∀ x : Word b, high r n x.val → t.mem x=v.mem x) :
      Returned P hb rd.finish t

inductive Supply (P : Engines e η g h) (ha : A.admissible d) (hb : 2^H≤b) :
    {i : ℕ} → Match A d (i+1) → State b → Prop
  | first {s : State b} (raw : Boot.Raw s e A d) :
      Supply P ha hb (i:=(First.top r n d).log2) (Trace.start ha) s
  | next {s t : State b} {i : ℕ} {m : Match A d (i+1)}
      (input : Link.Fresh s t m) (old : Returned P hb m t)
      (later : i < (First.top r n d).log2) :
      Supply P ha hb m t

omit [DecidableEq F] in
theorem Returned.active {l : ℕ} {m : Match A d l}
    (U : Returned P hb m s) : Active m := by
  cases U with | last done _ _ => exact done.active

omit [DecidableEq F] in
theorem Supply.active (U : Supply P ha hb m s) : Active m := by
  cases U with
  | first _ => exact active_start ha
  | next _ old _ => exact old.active

omit [DecidableEq F] in
theorem Returned.next (U : Returned P hb m s)
    (fresh : Link.Fresh (execute Counter.tick s) t m) : Supply P ha hb m t := by
  cases U with
  | last done oldActive frame =>
    refine .next fresh (.last done oldActive (fun x h => ?_)) ?_
    · exact (fresh.raw.frame x (.inr h)).trans (frame x h)
    · have lo := oldActive.1
      unfold lengthBits at lo
      unfold First.top
      omega

def kernelCode (make : Cmd) (C : Calls) (P : Engines e η g h) (y j : ℕ) :=
  Cmd.seq make (.seq (solve C P y j) (postlude P))

structure Adapter (P : Engines e η g h) (ha : A.admissible d) (hb : 2^H≤b)
    (make : Cmd) (C : Calls) (y j : ℕ) (K R ρ σ : ℝ) where
  area : Slots.base r n+10*r<2^b
  size : 1<b
  cell : P.cell n<2^b
  rates : Rates P r n H y j K R ρ σ
  exportCost : (fee P r n:ℝ) ≤ σ*heavy r n ρ
  site : ∀ {i}, (m : Match A d (i+1)) → Directory P m b H
  services : ∀ {i} {m : Match A d (i+1)}, Active m → Services (site m) C hb y j K R
  enter : ∀ {i} {m : Match A d (i+1)} {s : State b}, Supply P ha hb m s →
    (s.reg 190).val=i →
    ∃ B perm t k, Exec make s k t ∧ (k:ℝ) ≤ σ*(r*light r n ρ) ∧
      Forward (site m) s hb (Rebase.initial m) B perm t

theorem Adapter.step (W : Adapter P ha hb make C y j K R ρ σ)
    (U : Supply P ha hb m s) (ctr : (s.reg 190).val=i) :
    ∃ t k, ∃ rd : Round m,
      Exec (kernelCode make C P y j) s k t ∧
      Kept s t ∧ Outer.Posted t i rd.finish ∧ Returned P hb rd.finish t ∧
      ((k+1:ℕ):ℝ) ≤ (68*L r+1)*σ*ledger rd.buffers ρ := by
  obtain ⟨B,perm,a,k,load,setup,pre⟩ := W.enter U ctr
  have hi : s.reg 190=word b i := by rw [←ctr,word_round]
  obtain ⟨T,out,v,l,rd,run,state,bill,_⟩ := (W.services U.active).digit W.rates pre hi
  obtain ⟨t,done,kept,posted,fr⟩ := state.postlude ctr W.size W.cell
  refine ⟨t,_,rd,.seq load (.seq run done),kept,posted,
    .last state U.active (fun x h => fr _ (.inr (.inr h))),?_⟩
  have hρ := W.rates.pos
  have hσ := W.rates.base
  have cost : r*light r n ρ ≤ ledger rd.buffers ρ := by
    refine le_trans ?_ (rd.paths.tariff_floor rd.buffers hρ)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    unfold light
    have hn : (n:ℝ)≤((n+r:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n r
    gcongr
  have wide : 0≤σ*heavy r n ρ := by unfold heavy;positivity
  have bound := setup.trans (mul_le_mul_of_nonneg_left cost hσ)
  push_cast at bill ⊢
  linarith only [bound,wide,bill,W.exportCost]

noncomputable def Adapter.kernel {lanes : ℝ}
    (W : Adapter P ha hb make C y j K R ((r:ℝ)^η/lanes) σ) :
    Outer.Kernel (fun x => e x) ha b (kernelCode make C P y j) η lanes ((68*L r+1)*σ) where
  Ready m s := Supply P ha hb m s
  Closed m s := Returned P hb m s
  first := fun H _ _ mem =>
    .first (Search.SeedRAM.ColdStart.retain H.raw W.area (fun x _ => congrFun mem x))
  resume := fun H _ _ fresh => H.next fresh
  executeScale := by
    intro i m s U ctr
    obtain ⟨t,k,rd,run,kept,posted,closed,bill⟩ := W.step U ctr
    refine ⟨t,k,rd,run,by rw [kept.1,ctr],posted,closed,?_⟩
    exact le_trans (by exact_mod_cast Nat.le_succ k) bill

end WMI.PivotCache.Rebase.Register
