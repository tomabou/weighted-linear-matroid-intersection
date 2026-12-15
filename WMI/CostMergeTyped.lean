import WMI.CostMergeCounted

/-! Typed interface between one actual RAM merge and the algebraic
node of the ordered residual recursion. -/
namespace WMI.Cost.Merge
open WMI.RAM WMI.TensorPrune.Order WMI.TensorPrune.Residual
variable {F : Type} [Field F] {b n m z l r d : ℕ} {s : State b}
variable {S T : Finset (Fin n)}

def Represents (xs : List ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ j : ℕ, j ∈ xs ↔ ∃ e ∈ S, (e : Fin n).val = j

structure OrderedTape (s : State b) (p : ℕ) (S : Finset (Fin n)) where
  indices : List ℕ
  counted : Counted s p indices
  ordered : indices.Pairwise (· < ·)
  represents : Represents indices S

theorem Represents.bound {xs : List ℕ} (h : Represents xs S) {j : ℕ} (hj : j ∈ xs) : j<n := by
  obtain ⟨e, _, rfl⟩ := (h j).mp hj
  exact e.isLt

theorem Represents.disjoint {xs ys : List ℕ} (h : Represents xs S) (g : Represents ys T)
    (hd : Disjoint S T) : List.Disjoint xs ys := by
  rw [List.disjoint_left]
  intro x hx hy
  obtain ⟨e,h₁,h₂⟩ := (h x).mp hx
  obtain ⟨f,g₁,g₂⟩ := (g x).mp hy
  have he : e=f := Fin.ext (h₂.trans g₂.symm)
  exact Finset.disjoint_left.mp hd h₁ (he ▸ g₁)

theorem Represents.union {xs ys zs : List ℕ} (h : Represents xs S) (g : Represents ys T)
    (hm : ∀ j : ℕ, j∈zs ↔ j∈xs ∨ j∈ys) : Represents zs (S∪T) := by
  intro j
  rw [hm, h, g]
  simp only [Finset.mem_union, or_and_right, exists_or]

/-- Residual elimination zeroes every position in the left support, so
independence of the right support gives disjoint positions. No extra
tie-breaking hypotheses about column weights are required. -/
theorem residual_disjoint (U : Matrix (Fin m) (Fin n) F) (V : Matrix (Fin z) (Fin n) F)
    (L : (Fin m → F) →ₗ[F] (Fin z → F))
    (hp : ∀ i ∈ S, col V i = L (col U i))
    (hY : Basis (K := F) (lower (col U) (col V) L) T) :
    Disjoint S T := by
  rw [Finset.disjoint_left]
  intro i hiS hiT
  have hne : lower (col U) (col V) L i ≠ 0 :=
    hY.indep.ne_zero hiT
  exact hne (by unfold lower;rw [hp i hiS,sub_self])

theorem typed_union (x : OrderedTape s l S) (y : OrderedTape s r T)
    (a : CountedRoom b l r d x.indices.length y.indices.length)
    (h₁ : s.reg 174 = word b l) (h₂ : s.reg 175 = word b r) (h₃ : s.reg 176 = word b d)
    (hn : n ≤ 2^b) (hD : Disjoint S T) :
    ∃ t k, ∃ w : OrderedTape t d (S∪T),
      Exec code s k t ∧ k ≤ 17*(x.indices.length+y.indices.length)+9 ∧
      Frame s t d (x.indices.length+y.indices.length+1) ∧
      w.indices.length = x.indices.length+y.indices.length := by
  obtain ⟨t,k,z,ht,hk,hc,hf,hs,hm,hl⟩ :=
    counted_union ⟨h₁,h₂,h₃,x.counted,y.counted⟩ a
      (fun _ hi => (x.represents.bound hi).trans_le hn)
      (fun _ hi => (y.represents.bound hi).trans_le hn)
      x.ordered y.ordered (x.represents.disjoint y.represents hD)
  exact ⟨t,k,⟨z,hc,hs,x.represents.union y.represents hm⟩,ht,hk,hf,hl⟩

end WMI.Cost.Merge

