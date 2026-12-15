import WMI.SearchTreeTargets
import WMI.PivotActiveOrder
import WMI.PivotTwinDualLayout

/-!
# Active-only order and exact target intervals in a punched dictionary

No assumption on retired rows is used. Inside a band, both numerical
orientation and target extraction are indexed by the same physical
position, including holes.
-/
namespace WMI.Search.Build.Band
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}

theorem target_mem (x : Node) :
    x∈targets A side l k ↔
      Stripe.Eligible A side x ∧ l≤A.q.graph.rank x ∧ A.q.graph.rank x<k := by
  unfold targets suffixAt
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨_,h₀⟩,h₁⟩,h⟩ => ⟨h,h₀,h₁⟩,
    fun ⟨h,h₀,h₁⟩ => ⟨⟨⟨h.present,h₀⟩,h₁⟩,h⟩⟩

structure Ascending (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ)
    (pos : Node → ℕ) : Prop where
  range : ∀ x, Stripe.Eligible A side x → pos x<w
  sorted : ∀ x y, Stripe.Eligible A side x → Stripe.Eligible A side y →
    A.p.ordered x y=true → x≠y → pos x<pos y

theorem Ascending.order (ascending : Ascending A side w pos) :
    (targets A side l k).Pairwise (fun x y => pos x<pos y) := by
  have first : (targets A side l k).Pairwise (fun x y => A.p.ordered x y=true) :=
    (((A.p.columns_sorted A.state A.q.labels).filter _).filter _).filter _
  have second : (targets A side l k).Nodup :=
    ((A.q.graph.distinct.filter _).filter _).filter _
  exact (first.and second).imp_of_mem (fun {x y} hx hy ho =>
    ascending.sorted x y ((target_mem _).mp hx).1 ((target_mem _).mp hy).1 ho.1 ho.2)

omit [DecidableEq E] [DecidableEq K] in
theorem toEarlier (p : Priority E r) (x y : ℕ)
    (ord : p.ordered (.target side x) (.target side y)=true)
    (ne : Node.target side x ≠ .target side y) : Earlier p side x y := by
  unfold Priority.ordered at ord
  rw [decide_eq_true_eq] at ord
  simp only [Priority.rank] at ord
  have : x≠y := by rintro rfl;contradiction
  unfold Earlier
  omega

omit [DecidableEq E] [DecidableEq K] in
theorem active_left
    (matchL : ∀ e, pos (.target false (A.p.tag (.inl e)))=
      ((Z.data false).perm.symm (π (.inl e))).val)
    (active : ActiveOrder A
      (fun e => ((Z.data false).perm.symm (π (.inl e))).val) (fun i => (ρ.symm i).val)) :
    Ascending A false (cols r n) pos := by
  constructor
  · intro _ hx
    obtain ⟨e,rfl,_⟩ := hx
    rw [matchL];exact Fin.isLt _
  · intro _ _ hx hy ord ne
    obtain ⟨e,rfl,free,live⟩ := hx
    obtain ⟨f,rfl,away,wake⟩ := hy
    rw [matchL,matchL]
    exact active.left free live away wake (toEarlier _ _ _ ord ne)

omit [DecidableEq E] [DecidableEq K] in
theorem active_right
    (matchR : ∀ j : Fin r, pos (.target true (A.p.tag (A.state.b₁ j)))=(ρ.symm j).val)
    (active : ActiveOrder A
      (fun e => ((Z.data false).perm.symm (π (.inl e))).val) (fun i => (ρ.symm i).val)) :
    Ascending A true r pos := by
  constructor
  · intro _ hx
    obtain ⟨j,rfl,_⟩ := hx
    rw [matchR];exact Fin.isLt _
  · intro _ _ hx hy ord ne
    obtain ⟨i,rfl,live⟩ := hx
    obtain ⟨j,rfl,wake⟩ := hy
    rw [matchR,matchR]
    exact active.right live wake (toEarlier _ _ _ ord ne)

end WMI.Search.Build.Band
