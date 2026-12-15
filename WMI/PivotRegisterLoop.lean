import WMI.PivotRegisterMore

/-!
# Scale controller: a literal deficit loop, dual views and reset on exhaustion

This is a reduction to the per-trial grid and ordered restart contracts
in `Services`. In particular their correctness and clock bounds are
not consequences of merely having a semantic trace.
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

noncomputable def due (P : Engines e η g h) (H y j : ℕ) (K R : ℝ)
    (steps : Stage.Blocks u xs z k) (off : ℕ) : ℝ :=
  ∑ l ∈ range steps.size,
    roundsFee P r n H y j K R (off+l) (steps.successes l)
      (steps.epochs l).length (steps.flushLeft l)

theorem Services.blocks (D : Services G C hb y j K R)
    (L : Live G orig (PlaceFixed.layout P r n H perm) hb y j u B s) (empty : B.Empty)
    (blocks : Stage.Blocks u xs z k) (off : ℕ) :
    ∃ W out v ticks,
      Exec (loopCode C P y j) s ticks v ∧ Exit P orig (PlaceFixed.layout P r n H out) hb z W v ∧
      ((ticks+1:ℕ):ℝ) ≤ due P H y j K R blocks off ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  induction blocks generalizing s B perm off with
  | last burst done =>
    obtain ⟨T,v,m,run,post,bill,kept⟩ := D.finish L empty burst done off
    refine ⟨T,perm,v,m,run,post,?_,kept⟩
    simp only [due,Stage.Blocks.size,sum_range_one,Nat.add_zero]
    exact bill
  | @more a b next out wins tail cap es l run miss rest progress ih =>
    have pos : 0<b.state.deficit := by
      have eq := rest.decrease 0 rest.size_pos
      rw [rest.zero_eq,rest.success_zero] at eq
      rw [miss.effects.1] at eq
      omega
    obtain ⟨T,now,t,m,go,E,U,bill,keep⟩ := D.more L empty run miss pos off
    obtain ⟨W,endAt,v,p,later,final,paid,low⟩ := ih U E (off+1)
    refine ⟨W,endAt,v,_,go.prepend later,final,?_,fun x h => (low x h).trans (keep x h)⟩
    unfold due
    simp only [Stage.Blocks.size,sum_range_succ']
    rw [add_comm (∑ i ∈ range rest.size, _)]
    have h := add_le_add bill paid
    rw [show m+p+1=m+(p+1) by omega,Nat.cast_add]
    refine h.trans_eq ?_
    unfold due
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [show off+1+i=off+(i+1) by omega]
      rfl

theorem Services.compiled (D : Services G C hb y j K R)
    (L : Live G orig (PlaceFixed.layout P r n H perm) hb y j u B s)
    (empty : B.Empty) (path : u.Journey xs z) :
    ∃ k, ∃ steps : Stage.Blocks u xs z k, ∃ W out v ticks,
      Exec (loopCode C P y j) s ticks v ∧
      RAM.run (compile (loopCode C P y j)) (ticks+1) (word b 0) s=some v ∧
      Exit P orig (PlaceFixed.layout P r n H out) hb z W v ∧
      ((ticks+1:ℕ):ℝ) ≤ due P H y j K R steps 0 ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  obtain ⟨k,⟨steps⟩⟩ := path.split
  obtain ⟨W,out,v,ticks,run,done,paid,low⟩ := D.blocks L empty steps 0
  exact ⟨k,steps,W,out,v,ticks,run,run.run_compile D.text,done,paid,low⟩

end WMI.PivotCache.Rebase.Register
