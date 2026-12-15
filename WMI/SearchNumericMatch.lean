import WMI.SearchNumericSlots

/-!
# Selected rows and contiguous priority intervals give the GX cache

The geometric premises below concern only target positions. Source
positions follow from RAM inverse maps. `Agrees` is proved, not a
per-entry precondition on data supplied to the probe.
-/
namespace WMI.Search.Gather.Numeric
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
variable {inner : Cmd} {T : Warp} {U : Site} {before lo inv : ℕ}

def forwardCache (book : Twin.Book K r n) (Z : TwinDual.Layout r n) :=
  permute (Z.data false).perm (book.cache false)

def reverseCache (book : Twin.Book K r n) (Z : TwinDual.Layout r n) :=
  permute (Z.data true).perm (book.cache true)

structure Ordered (A : WMI.GX.Net.Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (Z : TwinDual.Layout r n) (C : Slots b) (side : Bool)
    (start amount : ℕ) : Prop where
  size : ∀ x ∈ C.cols, C.key x<amount
  locate : if side then
      ∀ j : Fin r, ∀ x ∈ C.cols, x=.target true (A.p.tag (A.state.b₁ j)) → start+C.key x=j.val
    else ∀ e : E, ∀ x ∈ C.cols, x=.target false (A.p.tag (.inl e)) →
      start+C.key x=((Z.data false).perm.symm (π (.inl e))).val

theorem crop_eval {C : Cache K r m} {R : Fin n → Fin r} (i : Fin n)
    (j : Fin (k*L)) (l : Fin m) (hi : j.val<amount) (hj : before*L+off+j.val=l.val) :
    (crop C R before off L k amount).eval i j=C.eval (R i) l := by
  rw [crop,pull_eval]
  have live : targetOrder m (before*L+off+j.val)=some l := by
    rw [hj,targetOrder,dite_eq_left l.isLt]
  simp only [ite_eq_left hi,live,Option.elim_some]

theorem left_agrees (physical : TwinDual.Present P Z book s H hb)
    (aligned : Twin.Aligned π σ τ book A)
    (calls : ∀ v ∈ vs, Stripe.Caller A false v)
    (order : Ordered A π Z C false (before*C.L+off) amount) :
    Agrees A C vs (crop (forwardCache book Z) (chosen Z aligned calls) before off C.L C.k amount) := by
  intro x hx i hi value prices j price data
  rcases data with ⟨e,vtag,xtag,_,_,rfl,_⟩|⟨e,vtag,_⟩
  · let z := (Z.data false).perm.symm (π (.inl e))
    have col : before*C.L+off+C.key x=z.val := order.locate e x hx xtag
    have row : (chosen Z aligned calls ⟨i,hi⟩ : Fin r)=j := Fin.ext (left_read aligned _ vtag).2
    erw [crop_eval (R:=chosen Z aligned calls) (amount:=amount) (before:=before) (off:=off)
      ⟨i,hi⟩ ⟨C.key x, Address.digit_lt (C.limit x hx) (C.bounded x hx)⟩ z (order.size _ hx) col,forwardCache,permute_eval,row]
    unfold z
    erw [Equiv.apply_symm_apply,(physical.one false).eval,aligned.left.field,A.q.grid.mat₀]
  · obtain ⟨j,vtag'⟩ := calls _ (List.getElem_mem hi)
    rw [vtag] at vtag'
    cases vtag'

theorem right_agrees (physical : TwinDual.Present P Z book s H hb)
    (aligned : Twin.Aligned π σ τ book A)
    (calls : ∀ v ∈ vs, Stripe.Caller A true v)
    (order : Ordered A π Z C true (before*C.L+off) amount) :
    Agrees A C vs
      (crop (transposed (reverseCache book Z)) (chosen Z aligned calls) before off C.L C.k amount) := by
  intro x hx i hi value prices j price data
  rcases data with ⟨e,vtag,_⟩|⟨e,vtag,xtag,_,_,rfl,_⟩
  · obtain ⟨f,vtag',_⟩ := calls _ (List.getElem_mem hi)
    rw [vtag] at vtag'
    cases vtag'
  · let z := (Z.data true).perm.symm (π (.inl e))
    have col : before*C.L+off+C.key x=j.val := order.locate j x hx xtag
    have row : (chosen Z aligned calls ⟨i,hi⟩ : Fin (cols r n))=z :=
      Fin.ext (right_read (Z:=Z) aligned _ vtag).2
    erw [crop_eval (R:=chosen Z aligned calls) (amount:=amount) (before:=before) (off:=off)
      ⟨i,hi⟩ ⟨C.key x, Address.digit_lt (C.limit x hx) (C.bounded x hx)⟩ j (order.size _ hx) col,transposed_eval,reverseCache,permute_eval,row]
    unfold z
    erw [Equiv.apply_symm_apply,(physical.one true).eval,aligned.right.field,A.q.grid.mat₁]

end WMI.Search.Gather.Numeric
