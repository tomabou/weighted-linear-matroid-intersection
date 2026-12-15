import WMI.PivotScaleBurst

/-! Exhaustion closes an amortization segment. A nonempty residual
starts the next segment in the actual same machine program, with empty
numerical history and a new plateau. -/
namespace WMI.PivotCache.ScaleLoop
open WMI.RAM WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Cost WMI.Cost.Trace
open WMI.Search WMI.Search.Cut Finset
open WMI.PivotCache.Rebase.Register (light heavy roots roots_range)
variable {E F : Type} [Field F] [Fintype E] [DecidableEq E] [DecidableEq F]
  {r w b k l i cap a : ℕ} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z u' : Stage c E E} {es : List Event} {s t v : State b}
  {xs : List (Stage.Receipt c E E)} {τ : List Cost.Entry} {lap finish : Cmd}
  {I : Stage c E E → ℕ → State b → Prop}
  {Done : Stage c E E → State b → Prop}
  {Γ K U V R ρ σ : ℝ}

set_option maxHeartbeats 1000000 in
theorem Service.renew (A : Service w lap finish I Done Γ K U V R)
    (h : I u 0 s) (seq : Stage.Burst u xs z) (step : z.Restart u' cap es)
    (pos : 0<z.state.deficit) (off : ℕ) :
    let ys := xs++[(z,cap,es)]
    ∃ t k, Twin.Loop.Prefix lap s k t ∧ I u' 0 t ∧
      (k:ℝ) ≤ group r Γ K U V R off xs.length ys.length
        (ys.flatMap Stage.Receipt.left).length := by
  intro ys
  obtain ⟨v,k,j,τ,go,hv,bill,receipts,pot⟩ := A.burst h seq
  obtain ⟨t,m,term,ret,pay⟩ := A.miss hv step pos
  have extension : Twin.Loop.Prefix lap s (k+(1+m+1)) t := by
    have tail : Twin.Loop.Prefix lap v (1+m+1+0) t :=
      .step (A.nonzero hv pos) term (.nil _)
    rw [Nat.add_zero] at tail
    exact Rebase.Register.link go tail
  refine ⟨t,_,extension,ret,?_⟩
  have rank : xs.length≤r := by have := (A.control h).2.2.2;have := seq.effect.1;omega
  let e := z.liveEntry (v.reg 141).val
  have upper (x : Bool) : Stage.mass x (τ++[e]) ≤ (if x then u.q.labels.length else r) := by
    rw [Stage.mass_concat,Stage.mass_cons,show Stage.mass x []=0 from rfl,Nat.add_zero]
    exact (Nat.add_le_add_left (z.live_spend A.pos (A.control hv).2.1 x) _).trans
      ((pot x).trans (u.potential_bound (s.reg 141).val x))
  have right : Stage.mass true (τ++[e])≤w-r+r := by
    have l := upper true
    simpa only [ite_true,(A.control h).2.2.1,Nat.sub_add_cancel A.wide] using l
  have bound := Rebase.Register.roots_le (d:=off) (τ++[e]) u.entry A.pos xs.length
    (by simp [receipts.length_eq]) rank (upper false) right
  have mass := mul_le_mul_of_nonneg_left bound A.root
  have rem : 0≤credit r j V := by unfold credit;have := A.full;positivity
  rw [show credit r 0 V=0 by simp [credit]] at bill
  have none : Stage.Receipt.left (z,cap,es) = [] := by
    simp [Stage.Receipt.left,step.2.1]
  have eq : roots r (w-r) (τ++[e])=roots r (w-r) τ + Real.sqrt (e.accepted r w:ℝ) := by
    simp [roots,List.sum_append,Nat.sub_add_cancel A.wide]
  rw [eq] at mass
  unfold tariff at pay
  dsimp only [e] at mass
  simp only [group,ys,List.length_append,List.length_singleton,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,none,List.append_nil]
  push_cast at pay ⊢
  linarith only [mass,bill,pay,rem]

noncomputable def amount (Γ K U V R : ℝ) (steps : Stage.Blocks u xs z k) (off : ℕ) : ℝ :=
  ∑ j ∈ range steps.size, group r Γ K U V R (off+j) (steps.successes j)
    (steps.epochs j).length (steps.flushLeft j)

theorem Service.blocks (A : Service w lap finish I Done Γ K U V R)
    (h : I u 0 s) (steps : Stage.Blocks u xs z k) (off : ℕ) :
    ∃ t a, Exec (program lap finish) s a t ∧ Done z t ∧
      ((a+1:ℕ):ℝ) ≤ amount Γ K U V R steps off := by
  induction steps generalizing s off with
  | last seq zero =>
    obtain ⟨t,a,run,done,bill⟩ := A.complete h seq zero off
    refine ⟨t,a,run,done,?_⟩
    simp only [amount,Stage.Blocks.size,sum_range_one,Nat.add_zero]
    exact bill
  | @more a b next out wins tail cap es l run miss rest progress ih =>
    have pos : 0<b.state.deficit := by
      have eq := rest.decrease 0 rest.size_pos
      rw [rest.zero_eq,rest.success_zero] at eq
      rw [miss.effects.1] at eq
      omega
    obtain ⟨v,k,go,post,bill⟩ := A.renew h run miss pos off
    obtain ⟨t,m,later,done,paid⟩ := ih post (off+1)
    refine ⟨t,_,go.prepend later,done,?_⟩
    unfold amount
    simp only [Stage.Blocks.size,sum_range_succ']
    rw [add_comm (∑ i ∈ range rest.size, _)]
    rw [show k+m+1=k+(m+1) by omega,Nat.cast_add]
    refine (add_le_add bill paid).trans_eq ?_
    unfold amount
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [show off+1+i=off+(i+1) by omega]
      rfl

end WMI.PivotCache.ScaleLoop
