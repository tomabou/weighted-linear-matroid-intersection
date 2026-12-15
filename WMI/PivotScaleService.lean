import WMI.PivotRegisterRates

/-!
# Representation-independent digit services

The common column-label type can be a sum with either the original
ground set or the *actual* retained subtype. Neither standalone
full-rank nor a synthetic weight-size condition is used here. Hardware
state and instruction commands are the same from one visit to the next.
-/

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

def program (lap finish : Cmd) := Cmd.seq (.loop 143 lap) finish

noncomputable def tariff (w : ℕ) (Γ K : ℝ) (u : Stage c E E) (s : State b) :=
  Γ + K*Real.sqrt ((u.liveEntry (s.reg 141).val).accepted r w : ℝ)

structure Service {c : GX.Scale D₀ D₁} (w : ℕ) (lap finish : Cmd)
    (I : Stage c E E → ℕ → State b → Prop)
    (Done : Stage c E E → State b → Prop)
    (Γ K U V R : ℝ) : Prop where
  pos : 0<r
  wide : r≤w
  root : 0≤K
  full : 0≤V
  control : ∀ {u i s}, I u i s → (s.reg 143).val=u.state.deficit ∧
    u.q.Cursor (s.reg 141).val ∧ u.q.labels.length=w ∧ u.state.deficit≤r
  hit : ∀ {u i s z cap es}, I u i s → u.Commit z cap es →
    let m := (Stage.Receipt.left (u,cap,es)).length
    ∃ t k, Exec lap s k t ∧ I z ((i+m)%blockSize r) t ∧
      (∀ x, quantity x (u.liveEntry (s.reg 141).val).tape +
        z.potential (t.reg 141).val x≤u.potential (s.reg 141).val x) ∧
      ((k+2:ℕ):ℝ) ≤ tariff w Γ K u s + (m:ℝ)*U + ((i+m)/blockSize r:ℕ)*V
  miss : ∀ {u i s z cap es}, I u i s → u.Restart z cap es → 0<u.state.deficit →
    ∃ t k, Exec lap s k t ∧ I z 0 t ∧
      ((k+2:ℕ):ℝ) ≤ tariff w Γ K u s + R
  last : ∀ {u i s}, I u i s → u.state.deficit=0 →
    ∃ t k, Exec finish s k t ∧ Done u t ∧ ((k+2:ℕ):ℝ) ≤ R

noncomputable def credit (r i : ℕ) (V : ℝ) := (i:ℝ)*(V/blockSize r)
noncomputable def charge (r : ℕ) (U V : ℝ) := U+V/blockSize r

theorem Service.accumulate (A : Service w lap finish I Done Γ K U V R)
    (h : I u i s) (go : u.Commit z cap es) :
    let m := (Stage.Receipt.left (u,cap,es)).length
    ∃ t k, Exec lap s k t ∧ I z ((i+m)%blockSize r) t ∧
      (∀ x, quantity x (u.liveEntry (s.reg 141).val).tape +
        z.potential (t.reg 141).val x≤u.potential (s.reg 141).val x) ∧
      ((k+2:ℕ):ℝ) + credit r ((i+m)%blockSize r) V ≤
        tariff w Γ K u s + (m:ℝ)*charge r U V + credit r i V := by
  intro m
  obtain ⟨t,k,run,post,pot,bill⟩ := A.hit h go
  refine ⟨t,k,run,post,pot,?_⟩
  have eq : (((i+m)%blockSize r:ℕ):ℝ) + (blockSize r:ℝ)*(((i+m)/blockSize r:ℕ):ℝ)
      = (i:ℝ)+m := by exact_mod_cast Nat.mod_add_div (i+m) (blockSize r)
  have bal := congrArg (·*(V/blockSize r)) eq
  have pos : (blockSize r:ℝ)≠0 := by unfold blockSize;positivity
  rw [add_mul,mul_assoc,mul_left_comm,mul_div_cancel₀ _ pos] at bal
  change ((k+2:ℕ):ℝ) ≤ tariff w Γ K u s+(m:ℝ)*U+((i+m)/blockSize r:ℕ)*V at bill
  unfold credit charge
  linarith only [bill,bal]

end WMI.PivotCache.ScaleLoop
