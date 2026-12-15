import WMI.CostMergeTyped
import WMI.PackedRows

/-! Ordered physical positions supply the exact finite enumeration used
by the final profile selector. The original order pointer and allocator
registers survive merging. -/
namespace WMI.Cost.Merge
open WMI.RAM WMI.TensorPrune.Order WMI.TensorPrune.Residual
variable {F : Type} [Field F] {b n l r d : ℕ} {s t : State b}
variable {S T : Finset (Fin n)}

theorem Tape.get {xs : List ℕ} {p : ℕ} (h : Tape s p xs) (i : Fin xs.length) :
    s.mem (word b (p+i.val)) = word b (xs.get i) := by
  induction xs generalizing p with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨j,hj⟩ := i
    cases j with
    | zero => exact h.1
    | succ j =>
      have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
      rw [show p+j.succ=p+1+j by omega]
      exact ih h.2 ⟨j,hj'⟩

namespace OrderedTape

def get {p : ℕ} (a : OrderedTape s p S) (i : Fin a.indices.length) : WMI.Cost.Wide.Kept S :=
  let h := a.represents.bound (List.get_mem _ i)
  ⟨⟨a.indices.get i,h⟩,by
    obtain ⟨e,he,ht⟩ := (a.represents (a.indices.get i)).mp (List.get_mem _ i)
    exact (Fin.ext ht : e = ⟨_,h⟩) ▸ he⟩

theorem get_bijective {p : ℕ} (a : OrderedTape s p S) : Function.Bijective a.get := by
  constructor
  · intro i j h
    have hk : a.indices.get i = a.indices.get j := congrArg (fun e => e.1.val) h
    apply Fin.ext
    have hN : a.indices.Nodup := a.ordered.imp Nat.ne_of_lt
    exact hN.getElem_inj_iff.mp hk
  · intro e
    have ht : e.1.val ∈ a.indices := (a.represents _).mpr ⟨e.1,e.2,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ht
    exact ⟨j,Subtype.ext (Fin.ext hj)⟩

noncomputable def equivIndices {p : ℕ} (a : OrderedTape s p S) :
    Fin a.indices.length ≃ WMI.Cost.Wide.Kept S :=
  Equiv.ofBijective a.get a.get_bijective

theorem length_eq {p : ℕ} (a : OrderedTape s p S) : a.indices.length = S.card := by
  have h := Fintype.card_congr a.equivIndices
  simpa [WMI.Cost.Wide.Kept] using h

noncomputable def enumeration {p : ℕ} (a : OrderedTape s p S) :
    Fin S.card ≃ WMI.Cost.Wide.Kept S :=
  (finCongr a.length_eq.symm).trans a.equivIndices

theorem memEnum {p : ℕ} (a : OrderedTape s p S) (i : Fin S.card) :
    s.mem (word b (p+1+i.val)) = word b (a.enumeration i).val.val :=
  a.counted.2.get ((finCongr a.length_eq.symm) i)

theorem toInput {p rows : ℕ} {ord : Equiv.Perm (Fin n)} (a : OrderedTape s p S)
    (hp : s.reg 191 = word b p)
    (hr : s.reg 132 = word b (WMI.Cost.Radix.layout rows n).src)
    (ht : ∀ j, s.mem (word b ((WMI.Cost.Radix.layout rows n).src+j.val)) = word b (ord j).val) :
    WMI.Cost.ProfileOrder.Input s p ord (Subtype.val ∘ a.enumeration) rows := by
  refine ⟨hp,hr,by rw [a.counted.1,a.length_eq],?_,ht⟩
  intro i
  exact a.memEnum i

end OrderedTape

theorem code_saved (z : Reg) (h : z.val<180 ∨ 189<z.val) :
    WMI.Packed.Rows.saves z code = true := by
  have ne (y : Reg) (hy : y.val≥180 ∧ y.val≤189) : z ≠ y :=
    fun e => by rw [e] at h;omega
  simp [code,setup,loop,body,side,both,tick,pickL,pickR,choose,block,
    WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,
    ne 180 (by decide),ne 181 (by decide),ne 182 (by decide),ne 183 (by decide),
    ne 184 (by decide),ne 185 (by decide),ne 186 (by decide),ne 187 (by decide),
    ne 188 (by decide),ne 189 (by decide)]

theorem preserves_reg {k : ℕ} (h : Exec code s k t) (z : Reg) (hz : z.val<180 ∨ 189<z.val) :
    t.reg z = s.reg z := WMI.Packed.Rows.saved h z (code_saved z hz)

theorem node_union {h : ℕ} (A : Matrix (Fin (height h+height h)) (Fin n) F)
    (L : (Fin (height h) → F) →ₗ[F] (Fin (height h) → F))
    (hp : ∀ i ∈ S, col (bottom A) i = L (col (top A) i))
    (P : Plan h (top A) S)
    (Q : Plan h (Matrix.of fun i e => lower (col (top A)) (col (bottom A)) L e i) T)
    (x : OrderedTape s l S) (y : OrderedTape s r T)
    (a : CountedRoom b l r d x.indices.length y.indices.length)
    (h₁ : s.reg 174 = word b l) (h₂ : s.reg 175 = word b r) (h₃ : s.reg 176 = word b d)
    (hn : n ≤ 2^b) :
    ∃ t k, ∃ w : OrderedTape t d (S∪T),
      Exec code s k t ∧ k ≤ 17*(S.card+T.card)+9 ∧ Frame s t d (S.card+T.card+1) ∧
      Plan (h+1) A (S∪T) ∧ w.indices.length = S.card+T.card := by
  obtain ⟨t,k,w,ht,hk,hf,hc⟩ := typed_union x y a h₁ h₂ h₃ hn
    (residual_disjoint (top A) (bottom A) L hp Q.correct)
  rw [x.length_eq,y.length_eq] at hk hf hc
  exact ⟨t,k,w,ht,hk,hf,Plan.node L P hp Q,hc⟩

end WMI.Cost.Merge

