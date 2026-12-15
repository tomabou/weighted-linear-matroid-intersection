import WMI.CostLeafEmit

/-! Actual counted leaf emits a certified prefix basis of its one-row
matrix, once the support plane has been built. -/
namespace WMI.Cost.Leaf
open WMI.RAM WMI.Cost.Merge WMI.TensorPrune.Order
variable {F : Type} [Field F] {b n base packets L dst jbits : ℕ} {s : State b}

theorem row_zero (M : Matrix (Fin 1) (Fin n) F) (h : ∀ e, M 0 e = 0) :
    Basis (K := F) (col M) ∅ := by
  refine ⟨by simp,?_⟩
  intro t i _
  have hZero : col M i=0 := by
    funext k
    have hk : k=0 := Subsingleton.elim _ _
    rw [hk]
    exact h i
  rw [hZero]
  exact Submodule.zero_mem _

theorem row_one (M : Matrix (Fin 1) (Fin n) F) (e : Fin n) (h : M 0 e≠0)
    (hl : ∀ i : Fin n, (M 0 i ≠ 0) → e ≤ i) : Basis (K := F) (col M) {e} := by
  refine ⟨?_,?_⟩
  · rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    exact fun heq => h (congrFun heq 0)
  · intro t i hi
    by_cases hz : M 0 i=0
    · have heq : col M i=0 := by
        funext k
        have hk : k=0 := Subsingleton.elim _ _
        rw [hk]
        exact hz
      rw [heq]
      exact Submodule.zero_mem _
    · have ht : e.val<t := (show e.val ≤ i.val from hl i hz).trans_lt hi
      have hmem : col M e ∈ Submodule.span F (col M '' (cut {e} t : Set (Fin n))) :=
        Submodule.subset_span ⟨e, by simp [cut,ht],rfl⟩
      have heq : (M 0 i / M 0 e) • col M e = col M i := by
        funext k
        have hk : k=0 := Subsingleton.elim _ _
        subst k
        exact div_mul_cancel₀ _ h
      exact heq ▸ Submodule.smul_mem _ _ hmem

theorem row_execution (M : Matrix (Fin 1) (Fin n) F) (A : Args s base packets L dst jbits)
    (h : Support s base packets L n (fun e => M 0 e ≠ 0))
    (hl : 0<L) (hL : L≤b) (hn : n≤packets*L)
    (hw : 1<b) (hb₁ : 2^jbits<b) (hb₂ : b≤2^jbits*2)
    (hd : dst+2≤2^b) (hs : base+packets<2^b) (hN : n≤2^b) :
    ∃ (t : State b) (k : ℕ) (S : Finset (Fin n)), ∃ tape : OrderedTape t dst S,
      Exec Leaf.code s k t ∧ k≤6*packets+9*(jbits+1)+21 ∧
      Frame s t dst 2 ∧ Basis (K := F) (col M) S ∧
      Plan 0 M S ∧ tape.indices.length = S.card ∧ S.card ≤ 1 := by
  obtain ⟨t,k,ht,hk,hf,ho⟩ := counted_leaf A h hl hL hn hw hb₁ hb₂ hd hs hN
  rcases ho with ⟨hc,he⟩ | ⟨e,hc,he,hm⟩
  · have hB := row_zero M (fun e => not_ne_iff.mp (he e))
    have hE : Represents [] (∅ : Finset (Fin n)) := by intro j;simp
    exact ⟨t,k,∅,⟨[],hc,List.Pairwise.nil,hE⟩,ht,hk,hf,hB,Plan.leaf hB (by simp),rfl,by simp⟩
  · have hB := row_one M e he hm
    have hE : Represents [e.val] ({e} : Finset (Fin n)) := by intro j;simp [eq_comm]
    exact ⟨t,k,{e},⟨[e.val],hc,List.pairwise_singleton _ _,hE⟩,ht,hk,hf,hB,
      Plan.leaf hB (by simp),by simp,by simp⟩

end WMI.Cost.Leaf

