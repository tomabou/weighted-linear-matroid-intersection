import WMI.SearchTallAxes

/-! # Exact right-side cache identity through a frozen physical row projection -/
namespace WMI.Search.Gather.Tall.Fixed
open WMI.Search.Gather.Numeric
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock WMI.PivotCache.Seed
variable {E K F₀ F₁ : Type} [Field K] {b h q a p k w d n r m L H valid addr amount off fee : ℕ}
variable {g g' : ℕ} {η : ℝ} {enc : K ≃ Fin q} {P : Twin.Engines enc η g g'}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
variable {s t origin : State b} {side : Bool} {pass : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {vs : Seen} {C : Slots b} {v x : Node}
variable {inner : Cmd} {W : Warp} {U : Site} {before lo inv : ℕ}
variable {vt : ℕ} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}

variable [DecidableEq E] [DecidableEq K]


variable {ρ : Equiv.Perm (Fin r)} {ub bb : ℕ}


structure Order (A : WMI.GX.Net.Priority.Stage c F₀ F₁) (ρ : Equiv.Perm (Fin r))
    (C : Slots b) (start amount : ℕ) : Prop where
  size : ∀ x∈C.cols, C.key x<amount
  locate : ∀ j : Fin r, ∀ x∈C.cols, x=.target true (A.p.tag (A.state.b₁ j)) →
    start+C.key x=(ρ.symm j).val

omit [DecidableEq E] [DecidableEq K] in
theorem right_agrees (physical : TwinDual.Present P Z book s H hb)
    (aligned : Twin.Aligned π σ τ book A)
    (calls : ∀ v ∈ vs, Stripe.Caller A true v)
    (order : Order A ρ C (before*C.L+off) amount) :
    Agrees A C vs
      (crop (transposed (axes ρ (reverseCache book Z))) (chosen Z aligned calls) before off C.L C.k amount) := by
  intro x hx i hi value prices j price data
  rcases data with ⟨e,vtag,_⟩|⟨e,vtag,xtag,_,_,rfl,_⟩
  · obtain ⟨f,vtag',_⟩ := calls _ (List.getElem_mem hi)
    rw [vtag] at vtag'
    cases vtag'
  · let z := (Z.data true).perm.symm (π (.inl e))
    have col : before*C.L+off+C.key x=(ρ.symm j).val := order.locate j x hx xtag
    have row : (chosen Z aligned calls ⟨i,hi⟩ : Fin (cols r n))=z :=
      Fin.ext (right_read (Z:=Z) aligned _ vtag).2
    erw [crop_eval (R:=chosen Z aligned calls) (amount:=amount) (before:=before) (off:=off)
      ⟨i,hi⟩ ⟨C.key x, Address.digit_lt (C.limit x hx) (C.bounded x hx)⟩ (ρ.symm j) (order.size _ hx) col,transposed_eval,
      axes,axes_eval,Equiv.apply_symm_apply,Equiv.refl_apply,reverseCache,permute_eval,row]
    unfold z
    erw [Equiv.apply_symm_apply,(physical.one true).eval,aligned.right.field,A.q.grid.mat₁]

end WMI.Search.Gather.Tall.Fixed
