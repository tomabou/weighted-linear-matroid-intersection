import WMI.CostPriorityWidth

/-!
# Original-width safety certificates for one represented scale

Uniform word size covers oriented duals, their differences, clipped
edits, and the actual priority/timestamp arithmetic. The argument does
not use a smaller retained ground size for the logarithm or weight bound.
-/
namespace WMI.Cost.PriceWidth
open WMI.RAM WMI.Contract WMI.Cost.Trace
open WMI.GX.Net.Priority WMI.GX.Net.Priority.Stage WMI.Search
noncomputable section

variable {E F : Type} [Field F] [DecidableEq E] [DecidableEq F] [Fintype E]
variable {r N d expo Q l : ℕ} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
variable {a out : Stage c E E}
variable {tape : List (Receipt c E E)}

theorem receipt_exec (h : a.Journey tape out) : ∀ z ∈ tape, z.1.dispatch = some z.2 := by
  induction h with
  | finish => simp
  | direct win _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact win.1
    · exact ih _ hz
  | adjust miss win _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact miss.1
    · rcases List.mem_cons.mp hz with rfl|hz
      · exact win.1
      · exact ih _ hz

/-- The four prices are originals or edited counterparts of the *same*
receipt. Sign flips (the right ABI uses opposite sign), sums and
differences all stay in signed bounds. -/
def keys (z : Receipt c E E) (e : E ⊕ Fin r) : List ℤ :=
  [z.1.x e, z.1.y e, z.1.p.editedLeft z.1.state z.2.2 z.1.x e,
    z.1.p.editedRight z.1.state z.2.2 z.1.y e]

structure SafeDigit (out : Stage c E E) (tape : List (Receipt c E E)) (b : ℕ) : Prop where
  final : ∀ e, Signed.Fits b (out.x e) ∧ Signed.Fits b (-out.y e)
  single : ∀ z ∈ tape, ∀ e, ∀ x ∈ keys z e, Signed.Fits b x ∧ Signed.Fits b (-x)
  pair : ∀ z ∈ tape, ∀ e f, ∀ x ∈ keys z e, ∀ y ∈ keys z f,
    Signed.Fits b (x+y) ∧ Signed.Fits b (x-y)
  clock : ∀ z ∈ tape, 2*(z.1.q.top+z.2.2.length+1)+1 < 2^b ∧
    ∀ side e, 2*(z.1.p.t side (z.1.p.tag e))+1 < 2^b

theorem safeDigit {labels : List E} {cut : ℕ} {hl : ∀ e, e ∈ labels}
    (h : (boot c hl cut).Journey tape out) (P : Program) (Q : ℕ)
    (hr : 0 < r) (hn : r ≤ N) (hlabels : labels.length ≤ N+r)
    (he : d+6 ≤ expo) (hlvl : l+1 ≤ lengthBits r N d)
    (hx : ∀ e, (c.u e).natAbs ≤ envelope r l) (hy : ∀ e, (c.v e).natAbs ≤ envelope r l) :
    out.Small (envelope r (l+1)) ∧
      SafeDigit out tape (wordBits (Cold.factor P Q d expo) N) := by
  let bits := wordBits (Cold.factor P Q d expo) N
  have hn' : 0 < N := hr.trans_le hn
  have hpoly : (N+2)^expo < 2^bits := by
    -- The same factor used in Contract.uniform dominates the scratch
    -- polynomial, independently of the finite matrix representation.
    let L := max d expo + 4
    have hw : width P L N ≤ bits := by
      apply (width_bounds P L N).2.trans
      unfold bits wordBits Cold.factor logUnit L
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hs := (poly_fits P L N).trans_le (Nat.pow_le_pow_right (by decide) hw)
    refine lt_of_le_of_lt ?_ hs
    exact Nat.pow_le_pow_right (by omega) (by unfold L;omega)
  obtain ⟨hfin,hall⟩ := h.boot_prices hx hy hr
  rw [envelope_step] at hfin hall
  obtain ⟨_,hclock⟩ := h.top_bound hr (boot_clock hl cut hlabels hr)
  have hk (z : Receipt c E E) (hz : z ∈ tape) (e : E ⊕ Fin r) (x : ℤ) (hmem : x ∈ keys z e) :
      x.natAbs ≤ envelope r (l+1)+2 := by
    obtain ⟨hs,he'⟩ := hall z hz
    simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    · have := (hs e).1;omega
    · have := (hs e).2;omega
    · exact (he' e).1
    · exact (he' e).2
  have fit {x : ℤ} (hx : x.natAbs ≤ 2*envelope r (l+1)+4) : Signed.Fits bits x :=
    fit_difference P Q hn hn' hlvl he hx
  refine ⟨hfin,⟨?_,?_,?_,?_⟩⟩
  · intro e
    have h₀ := (hfin e).1
    have h₁ := (hfin e).2
    exact ⟨fit (by omega),fit (by rw [Int.natAbs_neg];omega)⟩
  · intro z hz e x hmem
    have h := hk z hz e x hmem
    exact ⟨fit (by omega),fit (by rw [Int.natAbs_neg];omega)⟩
  · intro z hz e f x hmx y hmy
    have h₀ := hk z hz e x hmx
    have h₁ := hk z hz f y hmy
    exact ⟨fit ((Int.natAbs_add_le _ _).trans (by omega)),
      fit ((Int.natAbs_sub_le _ _).trans (by omega))⟩
  · intro z hz
    exact native_priority hr hn (le_refl (N+r)) (by omega) hpoly (hclock z hz) (receipt_exec h z hz)

end
end WMI.Cost.PriceWidth

