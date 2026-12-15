import WMI.PivotRegisterCharge

/-! # The same amortization when the Step ends with a failed search -/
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

variable {u' : Solver.Phase m}

omit [DecidableEq F] in
theorem link {a b : ℕ} {s t v : State k}
    (left : Twin.Loop.Prefix probe s a t) (right : Twin.Loop.Prefix probe t b v) :
    Twin.Loop.Prefix probe s (a+b) v := by
  induction left with
  | nil => rwa [Nat.zero_add]
  | step p h _ ih => rw [Nat.add_assoc];exact .step p h (ih right)

set_option maxHeartbeats 1400000 in
theorem Services.more (D : Services G C hb y j K R)
    (L : Live G orig Z hb y j u B s) (empty : B.Empty)
    (seq : Stage.Burst u xs z) (step : z.Restart u' cap es)
    (pos : 0<z.state.deficit) (off : ℕ) :
    let ys := xs++[(z,cap,es)]
    ∃ T perm v ticks,
      Twin.Loop.Prefix (lap C P y j) s ticks v ∧ T.Empty ∧
      Live G orig (PlaceFixed.layout P r n H perm) hb y j u' T v ∧
      (ticks:ℝ) ≤ roundsFee P r n H y j K R off xs.length ys.length
        (ys.flatMap Stage.Receipt.left).length ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  intro ys
  obtain ⟨T,t,m,k,τ,run,S,trace,paid,events,debit,low⟩ := D.burst L seq
  obtain ⟨J,perm,v,l,reset,cost,E,U,f⟩ := D.depleted S step pos
  have extension : Twin.Loop.Prefix (lap C P y j) s (m+(1+l+1)) v := by
    have tail : Twin.Loop.Prefix (lap C P y j) t (1+l+1+0) v :=
      .step (S.pos pos) reset (.nil _)
    rw [Nat.add_zero] at tail
    exact link run tail
  refine ⟨J,perm,v,_,extension,E,U,?_,fun x h => (f x h).trans (low x h)⟩
  have rank : xs.length≤r := by have := L.ready.phase.clock.2.1;have := seq.effect.1;omega
  let e := z.liveEntry (t.reg 141).val
  have upper (x : Bool) : Stage.mass x (τ++[e]) ≤ (if x then u.q.labels.length else r) := by
    rw [Stage.mass_concat,Stage.mass_cons,show Stage.mass x []=0 from rfl,Nat.add_zero]
    exact (Nat.add_le_add_left (z.live_spend D.input.1 S.ready.live.cursor x) _).trans
      ((debit x).trans (u.potential_bound (s.reg 141).val x))
  have right : Stage.mass true (τ++[e])≤n+r := by
    have l := upper true;simpa only [ite_true,L.ready.phase.labels,Solver.length] using l
  have bound := roots_le (d:=off) (τ++[e]) u.entry D.input.1 xs.length
    (by simp [events.length_eq]) rank (upper false) right
  have mass := mul_le_mul_of_nonneg_left bound D.nonneg
  have clock := merge_charge D.input.1 empty trace
  have none : Stage.Receipt.left (z,cap,es) = [] := by
    simp [Stage.Receipt.left,step.2.1]
  have eq : roots r n (τ++[e])=roots r n τ + Real.sqrt (e.accepted r (n+r):ℝ) := by
    simp [roots,List.sum_append]
  rw [eq] at mass
  unfold weight power at cost
  rw [S.ready.phase.labels,Solver.length] at cost
  dsimp only at clock
  dsimp only [e] at mass
  simp only [roundsFee,ys,List.length_append,List.length_singleton,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,none,List.append_nil]
  push_cast at cost ⊢
  linarith only [mass,clock,paid,cost]

end WMI.PivotCache.Rebase.Register
