import WMI.CostSemanticAll

/-!
# Price bit lengths of the actual semantic controller

A committed path can perform a failed-return unit edit and an exchange
unit edit on a key. An adjustment can perform one failed-return edit
and a clipped Hungarian move. Charging three units per augmentation
is valid even if these edit events happen on the same key. The clipped
moves telescope with the real cumulative delta. Priorities are kept
separate, and changing a priority does not change a price.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.GX.Augment
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]

variable {a b out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {cap : ℕ} {es : List Event}
variable {M : ℕ}

def Small (a : Stage c F₀ F₁) (M : ℕ) : Prop :=
    ∀ z : E ⊕ Fin r, (a.x z).natAbs ≤ M ∧ (a.y z).natAbs ≤ M

omit [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] in
theorem Small.mono (h : a.Small M) {N : ℕ} (hle : M ≤ N) : a.Small N :=
  fun z => ⟨(h z).1.trans hle,(h z).2.trans hle⟩

variable {p : Priority E r} {s : c.At}

omit [DecidableEq K] in
theorem editedLeft_le (x : Labels E r) (z : E ⊕ Fin r) :
    (p.editedLeft s es x z).natAbs ≤ (x z).natAbs+1 := by
  cases z with
  | inr => simp [Priority.editedLeft]
  | inl e =>
    simp only [Priority.editedLeft]
    split
    · exact Int.natAbs_sub_le _ 1
    · omega

omit [DecidableEq K] in
theorem editedRight_le (y : Labels E r) (z : E ⊕ Fin r) :
    (p.editedRight s es y z).natAbs ≤ (y z).natAbs+1 := by
  cases z with
  | inr => simp [Priority.editedRight]
  | inl e =>
    simp only [Priority.editedRight]
    split
    · exact Int.natAbs_add_le _ 1
    · omega

theorem afterLeft_le (L R : Slots E r) (x : Labels E r) (z : E ⊕ Fin r) :
    (afterLeft L R x z).natAbs ≤ (x z).natAbs+1 := by
  cases z with
  | inr => simp [afterLeft]
  | inl e =>
    simp only [afterLeft]
    split
    · exact Int.natAbs_sub_le _ 1
    · omega

theorem afterRight_le (L R : Slots E r) (y : Labels E r) (z : E ⊕ Fin r) :
    (afterRight L R y z).natAbs ≤ (y z).natAbs+1 := by
  cases z with
  | inr => simp [afterRight]
  | inl e =>
    simp only [afterRight]
    split
    · exact Int.natAbs_add_le _ 1
    · omega

theorem Commit.small (h : a.Commit b cap es) (hs : a.Small M) : b.Small (M+2) := by
  obtain ⟨_,_,ps,_,marks,_,_,_,_,_,_,_,_,_,_,_,hx,hy,_⟩ := h
  intro z
  rw [hx,hy]
  have h₀ := afterLeft_le a.state.b₀ (a.q.v₀.applyLeft (a.q.stream₀ ps)).basic
    (a.p.editedLeft a.state es a.x) z
  have h₁ := afterRight_le a.state.b₀ (a.q.v₀.applyLeft (a.q.stream₀ ps)).basic
    (a.p.editedRight a.state es a.y) z
  have h₂ := editedLeft_le (p:=a.p) (es:=es) (s:=a.state) a.x z
  have h₃ := editedRight_le (p:=a.p) (es:=es) (s:=a.state) a.y z
  have hL := (hs z).1
  have hR := (hs z).2
  constructor <;> omega

/-- Explicitly account for saturating subtraction D-d in both sides. -/
theorem lower_le {X : Type} (x : X → ℤ) (dist : X → ℕ) (D : ℕ) (z : X) :
    (lowerPrice x dist D z).natAbs ≤ (x z).natAbs+D := by
  unfold lowerPrice
  have h := Int.natAbs_sub_le (x z) ((D-dist z : ℕ):ℤ)
  exact h.trans (Nat.add_le_add_left (Nat.sub_le _ _) _)

theorem raise_le {X : Type} (x : X → ℤ) (dist : X → ℕ) (D : ℕ) (z : X) :
    (raisePrice x dist D z).natAbs ≤ (x z).natAbs+D := by
  unfold raisePrice
  have h := Int.natAbs_add_le (x z) ((D-dist z : ℕ):ℤ)
  exact h.trans (Nat.add_le_add_left (Nat.sub_le _ _) _)

variable [Fintype E]

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem Restart.small (h : a.Restart b cap es) (hs : a.Small M) :
    b.Small (M+1+(b.delta-a.delta)) := by
  obtain ⟨_,_,D,hpos,_,_,_,_,hd,_,hx,hy,_⟩ := h
  intro z
  rw [hx,hy,hd,Nat.add_sub_cancel_left]
  have h₀ (f : E ⊕ Fin r → ℕ) :=
    lower_le (a.p.editedLeft a.state es a.x) f D z
  have h₁ (f : E ⊕ Fin r → ℕ) :=
    raise_le (a.p.editedRight a.state es a.y) f D z
  have h₂ := editedLeft_le (p:=a.p) (es:=es) (s:=a.state) a.x z
  have h₃ := editedRight_le (p:=a.p) (es:=es) (s:=a.state) a.y z
  exact ⟨(h₀ _).trans (Nat.add_le_add_right (h₂.trans (Nat.add_le_add_right (hs z).1 _)) _),
    (h₁ _).trans (Nat.add_le_add_right (h₃.trans (Nat.add_le_add_right (hs z).2 _)) _)⟩

def Envelope (a : Stage c F₀ F₁) (M : ℕ) : Prop :=
  a.Small (M+3*(r-a.state.deficit)+a.delta) ∧ a.state.deficit ≤ r ∧ a.delta ≤ 5*r

omit [Fintype E] in
theorem Commit.envelope (h : a.Commit b cap es) (hA : a.Envelope M) : b.Envelope M := by
  obtain ⟨ha,hr,hd⟩ := hA
  obtain ⟨hdef,hδ⟩ := h.same_delta
  exact ⟨(h.small ha).mono (by omega),by omega,by omega⟩

/-- A miss is not charged as a paid augmentation, but its extra unit
is paid by the immediately following success. The intermediate state
need not satisfy the tighter boundary envelope. -/
theorem Restart.envelope (h : a.Restart b cap es) {d' : Stage c F₀ F₁}
    {cap' es'} (win : b.Commit d' cap' es') (hA : a.Envelope M) :
    d'.Envelope M ∧ b.Small (M+3*(r-b.state.deficit)+b.delta+1) := by
  obtain ⟨ha,hr,hd⟩ := hA
  obtain ⟨hstate,hshift,_⟩ := h.effects
  have hdef : b.state.deficit = a.state.deficit := congrArg Boundary.deficit hstate
  obtain ⟨hwin,hδ⟩ := win.same_delta
  have hm : b.Small (M+3*(r-b.state.deficit)+b.delta+1) :=
    (h.small ha).mono (by omega)
  have hp := b.q.hp.budget
  have hb : b.delta ≤ 5*r := by
    have he : b.delta+1 ≤ b.state.deficit*(b.delta+1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact ⟨⟨(win.small hm).mono (by omega),by omega,by omega⟩,hm⟩

/-- All pre-epoch prices are bounded, including the snapshot immediately
after a failed search and its clipped adjustment. -/
theorem Journey.envelope (h : a.Journey tape out) (hA : a.Envelope M) :
    out.Envelope M ∧ ∀ z ∈ tape, z.1.Small (M+8*r+1) := by
  induction h with
  | finish => exact ⟨hA,by simp⟩
  | direct step _ ih =>
    obtain ⟨hf,hrows⟩ := ih (step.envelope hA)
    refine ⟨hf,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|ht
    · exact hA.1.mono (by have := hA.2.2;omega)
    · exact hrows z ht
  | adjust miss step _ ih =>
    obtain ⟨hD,hB⟩ := miss.envelope step hA
    obtain ⟨hf,hrows⟩ := ih hD
    refine ⟨hf,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|ht
    · exact hA.1.mono (by have := hA.2.2;omega)
    · rcases List.mem_cons.mp ht with rfl|ht
      · have hh := step.same_delta.2
        exact hB.mono (by have := hD.2.2;omega)
      · exact hrows z ht

omit [DecidableEq K] [Fintype E] in
/-- Envelope at the head of a digit. The sources of singleton prices
are the previous *ordered* left and right bases respectively. -/
theorem boot_envelope {labels : List E} (hl : ∀ e, e ∈ labels) (cut : ℕ)
    (hx : ∀ e, (c.u e).natAbs ≤ M) (hy : ∀ e, (c.v e).natAbs ≤ M) :
    (boot c hl cut).Envelope (2*M+1) := by
  have hl' (e : E) : (2*c.u e+1).natAbs ≤ 2*M+1 := by
    refine (Int.natAbs_add_le _ 1).trans ?_
    rw [Int.natAbs_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hx e)) _
  have hr' (e : E) : (2*c.v e+1).natAbs ≤ 2*M+1 := by
    refine (Int.natAbs_add_le _ 1).trans ?_
    rw [Int.natAbs_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hy e)) _
  have hinit : (boot c hl cut).state.deficit = r := c.initial_deficit
  have hd : (boot c hl cut).delta = 0 := rfl
  refine ⟨?_,hinit.le,by rw [hd];omega⟩
  rw [hinit,hd,Nat.sub_self]
  intro z
  cases z with
  | inl j => exact ⟨hl' j,hr' j⟩
  | inr i => exact ⟨hl' (c.q i),hr' (c.q (c.π i))⟩

/-- A digit's closing prices and all epoch snapshots. The additional
two-unit margin includes the exact failed-return edits immediately
after search, before an actual pivot or clipping pass. -/
theorem Journey.boot_prices {labels : List E} {cut : ℕ} {hl : ∀ e, e ∈ labels}
    {out : Stage c E E} {tape : List (Receipt c E E)}
    (h : (boot c hl cut).Journey tape out)
    (hx : ∀ e, (c.u e).natAbs ≤ M) (hy : ∀ e, (c.v e).natAbs ≤ M) (hr : 0 < r) :
    out.Small (2*M+9*r) ∧
    ∀ z ∈ tape, z.1.Small (2*M+9*r+1) ∧
      ∀ e, (z.1.p.editedLeft z.1.state z.2.2 z.1.x e).natAbs ≤ 2*M+9*r+2 ∧
        (z.1.p.editedRight z.1.state z.2.2 z.1.y e).natAbs ≤ 2*M+9*r+2 := by
  obtain ⟨hfin,hall⟩ := h.envelope (boot_envelope hl cut hx hy)
  refine ⟨hfin.1.mono (by have := hfin.2.2;omega),?_⟩
  intro z hz
  have hs := (hall z hz).mono (show 2*M+1+8*r+1 ≤ 2*M+9*r+1 by omega)
  refine ⟨hs,?_⟩
  intro e
  exact ⟨(editedLeft_le _ _).trans (Nat.add_le_add_right (hs e).1 _),
    (editedRight_le _ _).trans (Nat.add_le_add_right (hs e).2 _)⟩

end
end WMI.GX.Net.Priority.Stage

namespace WMI.Cost.PriceWidth
open WMI.RAM WMI.Contract WMI.Cost.Trace WMI.GX.Solver WMI.GX.Net.Priority.Stage
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] {r n d i cut l : ℕ} {a : Problem F r n}

def envelope (r l : ℕ) := 9*r*2^l-9*r

theorem envelope_step (r l : ℕ) : 2*envelope r l+9*r = envelope r (l+1) := by
  unfold envelope
  have h := Nat.mul_le_mul_left (9*r) (Nat.one_le_pow l 2 (by decide))
  rw [Nat.mul_one] at h
  rw [pow_succ,← Nat.mul_assoc]
  omega

theorem envelope_mono (r : ℕ) : Monotone (envelope r) := by
  intro i j h
  unfold envelope
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) _

def MatchSmall (m : Match a d i) (M : ℕ) :=
  ∀ e, (m.u e).natAbs ≤ M ∧ (m.v e).natAbs ≤ M

omit [DecidableEq F] in
theorem init (ha : a.admissible d) : MatchSmall (start ha) (envelope r 0) := by
  intro e
  have he (w : Fin n ⊕ Fin r → ℤ) (h : w = fun _ => 0)
      (v : GX.Perfect (GX.pad a.left) (GX.pad a.right) (fun _ => 0)) :
      ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr v).u = v.u ∧
      ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr v).v = v.v := by
    cases h
    exact ⟨rfl,rfl⟩
  have h := he _ (goal_initial ha) (GX.Perfect.start a.left a.right)
  change ( (start ha).u e).natAbs ≤ _ ∧ ((start ha).v e).natAbs ≤ _ at *
  rw [show (start ha).u = (GX.Perfect.start a.left a.right).u from h.1,
    show (start ha).v = (GX.Perfect.start a.left a.right).v from h.2]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

omit [DecidableEq F] in
theorem finish_small {m : Match a d (i+1)} {out : Phase m} {M : ℕ} {full : out.state.deficit = 0}
    (h : out.Small M) : MatchSmall (close m out full) M := by
  have aux {W W' : Fin n ⊕ Fin r → ℤ} (h : W = W')
      (v : GX.Perfect (GX.pad a.left) (GX.pad a.right) W') :
      ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr v).u = v.u ∧
      ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr v).v = v.v := by
    cases h
    exact ⟨rfl,rfl⟩
  have he := aux (round_goal m).symm (out.q.hp.finish full)
  intro e
  rw [show (close m out full).u = (out.q.hp.finish full).u from he.1,
    show (close m out full).v = (out.q.hp.finish full).v from he.2]
  exact h (.inl e)

theorem step {m : Match a d (i+1)} {out : Phase m} {full : out.state.deficit = 0}
    {tape : List (Receipt (round m) (Ground n r) (Ground n r))}
    (h : (GX.Net.Priority.boot (round m) cover cut).Journey tape out)
    (hr : 0 < r) (hm : MatchSmall m (envelope r l)) :
    MatchSmall (close m out full) (envelope r (l+1)) ∧
      ∀ z ∈ tape, z.1.Small (envelope r (l+1)+1) ∧
      ∀ e, (z.1.p.editedLeft z.1.state z.2.2 z.1.x e).natAbs ≤ envelope r (l+1)+2 ∧
        (z.1.p.editedRight z.1.state z.2.2 z.1.y e).natAbs ≤ envelope r (l+1)+2 := by
  rw [←envelope_step]
  obtain ⟨hf,hz⟩ := h.boot_prices (fun e => (hm e).1) (fun e => (hm e).2) hr
  exact ⟨finish_small hf,hz⟩

theorem BilledEnd {m : Match a d i} {t : Chain a d i m} {logs : List (List Log)}
    (R : Billed a d cut t logs) (hr : 0 < r) (hm : MatchSmall m (envelope r l)) :
    MatchSmall t.finish (envelope r (l+i)) := by
  induction R generalizing l with
  | done => simpa only [Nat.add_zero,Chain.finish] using hm
  | @step i m out tape full R pay tail rest hrest ih =>
    have hp := (step (full:=full) pay.1 hr hm).1
    rw [←endpoint pay] at hp
    rw [show l+(i+1)=l+1+i by omega]
    exact ih hp

theorem poly (hr : r ≤ n) {l : ℕ} (hl : l ≤ lengthBits r n d) :
    envelope r l ≤ 4*(n+2)^(d+5) := by
  have hp := scales_pow (top:=goalBound r ((n+2)^d)) (le_refl _) hr (le_refl ((n+2)^d))
  have hfit : 2^l ≤ 2*(n+2)^(d+3) := (Nat.pow_le_pow_right (by decide) hl).trans hp
  have h₁ : 9*r ≤ 2*(n+2)^2 := by nlinarith [sq_nonneg ((n:ℤ)-2)]
  have h₂ := Nat.mul_le_mul h₁ hfit
  unfold envelope
  refine (Nat.sub_le _ _).trans (h₂.trans ?_)
  rw [show 2*(n+2)^2*(2*(n+2)^(d+3)) = 4*(n+2)^(d+5) by
    rw [show d+5=2+(d+3) by omega,pow_add];ring]

/-- Uniform original-width fit for a signed price, a two-price
difference, and temporary edits. Four margin units cover the two
one-unit edits on each input price; no choice of b based on prices. -/
theorem fit_difference {x : ℤ} {l w : ℕ} (P : Program) (Q : ℕ) (hr : r ≤ n) (hn : 0 < n)
    (hl : l ≤ lengthBits r n d) (hw : d+6 ≤ w) (hx : x.natAbs ≤ 2*envelope r l+4) :
    Signed.Fits (wordBits (Cold.factor P Q d w) n) x := by
  have h := poly hr (d:=d) hl
  have hmul := Nat.mul_le_mul_right ((n+2)^(d+5)) (show 3 ≤ n+2 by omega)
  rw [mul_comm (n+2),← pow_succ] at hmul
  have hb : 3*(n+2)^(d+5) ≤ (n+2)^w := hmul.trans (Nat.pow_le_pow_right (by omega) hw)
  have hpos : 0 < (n+2)^(d+5) := by positivity
  exact Signed.fits_scratch (by omega)

end
end WMI.Cost.PriceWidth

