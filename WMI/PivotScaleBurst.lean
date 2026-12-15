import WMI.PivotScaleService
import WMI.PivotRegisterMore

/-! Actual machine counters and live-cursor charge across a maximal
successful segment. Credits are in real units of *unpaid* eager refresh:
the final residual credit may be dropped only because partial flushes
are paid by the separate terminal/exhaustion charge. -/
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

theorem Service.nonzero (A : Service w lap finish I Done Γ K U V R)
    (h : I u i s) (pos : 0<u.state.deficit) : s.reg 143≠word b 0 := by
  intro eq
  have ct := (A.control h).1
  rw [eq,word_val,Nat.zero_mod] at ct
  omega

theorem Service.burst (A : Service w lap finish I Done Γ K U V R)
    (h : I u i s) (seq : Stage.Burst u xs z) :
    ∃ t k j τ, Twin.Loop.Prefix lap s k t ∧ I z j t ∧
      (k:ℝ)+credit r j V ≤ (xs.length:ℝ)*Γ+K*roots r (w-r) τ +
        ((xs.flatMap Stage.Receipt.left).length:ℝ)*charge r U V + credit r i V ∧
      List.Forall₂ Stage.Effective xs τ ∧
      ∀ x, Stage.mass x τ + z.potential (t.reg 141).val x ≤ u.potential (s.reg 141).val x := by
  induction seq generalizing s i with
  | nil => exact ⟨_,0,_,[],.nil _,h,by simp [roots],.nil,fun _ => by simp [Stage.mass]⟩
  | @cons a z out cap es tail hit rest ih =>
    obtain ⟨v,k,go,step,debit,bill⟩ := A.accumulate h hit
    obtain ⟨t,l,j,τ,run,post,cost,trace,pot⟩ := ih step
    let e := a.liveEntry (s.reg 141).val
    refine ⟨t,_,j,e::τ,.step (A.nonzero h (by have := hit.same_delta;omega)) go run,post,
      ?_,.cons ⟨_,(A.control h).2.1,hit.1,rfl⟩ trace,?_⟩
    · unfold tariff at bill
      simp only [e,roots,List.map_cons,List.sum_cons,List.length_cons,
        List.flatMap_cons,List.length_append,Nat.sub_add_cancel A.wide] at cost ⊢
      push_cast at bill ⊢
      linarith only [bill,cost]
    · intro x
      rw [Stage.mass_cons]
      have w := debit x
      have l := pot x
      dsimp only [e]
      omega

noncomputable def group (r : ℕ) (Γ K U V R : ℝ) (offset wins count pivots : ℕ) :=
  (count:ℝ)*Γ+K*((offset+1:ℝ)*(wins+1:ℝ)+6*r*(1/(offset+1:ℝ)))+
    (pivots:ℝ)*charge r U V + R

theorem Service.complete (A : Service w lap finish I Done Γ K U V R)
    (h : I u 0 s) (seq : Stage.Burst u xs z) (zero : z.state.deficit=0) (off : ℕ) :
    ∃ t k, Exec (program lap finish) s k t ∧ Done z t ∧
      ((k+1:ℕ):ℝ) ≤ group r Γ K U V R off xs.length xs.length
        (xs.flatMap Stage.Receipt.left).length := by
  obtain ⟨v,k,j,τ,go,hv,bill,receipts,pot⟩ := A.burst h seq
  obtain ⟨t,m,term,ret,pay⟩ := A.last hv zero
  have pos : v.reg 143=word b 0 := by rw [←word_round (v.reg 143),(A.control hv).1,zero]
  refine ⟨t,_,.seq (go.close pos) term,ret,?_⟩
  have rank : xs.length≤r := by have := (A.control h).2.2.2;have := seq.effect.1;omega
  have upper (x : Bool) := le_trans (Nat.le_add_right _ _) ((pot x).trans
    (u.potential_bound (s.reg 141).val x))
  have right : Stage.mass true τ≤w-r+r := by
    have l := upper true;simpa only [ite_true,(A.control h).2.2.1,Nat.sub_add_cancel A.wide] using l
  have bound := Rebase.Register.roots_le (d:=off) τ u.entry A.pos xs.length
    (by have := receipts.length_eq;omega) rank (upper false) right
  have mass := mul_le_mul_of_nonneg_left bound A.root
  have rem : 0≤credit r j V := by unfold credit;have := A.full;positivity
  rw [show credit r 0 V=0 by simp [credit]] at bill
  unfold group
  push_cast at pay ⊢
  linarith only [bill,pay,mass,rem]

end WMI.PivotCache.ScaleLoop
