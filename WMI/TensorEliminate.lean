import WMI.TensorRecursion
import Mathlib.LinearAlgebra.Prod

/-! Finite-field row residuals for selecting the small pivot-row minor.
This file certifies elimination algebra; its finite loops are not yet
compiled to the flat ISA. -/
namespace WMI.TensorPrune.Eliminate

open scoped BigOperators

variable {K : Type} [Field K] {d : ℕ}

abbrev Vec (K : Type) (d : ℕ) := Fin d → K
abbrev Pivot (K : Type) (d : ℕ) := Fin d × Vec K d

def erase (p : Pivot K d) : Vec K d →ₗ[K] Vec K d where
  toFun x := x - x p.1 • p.2
  map_add' x y := by
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c x := by
    ext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def reduce : List (Pivot K d) → Vec K d →ₗ[K] Vec K d
  | [] => LinearMap.id
  | p::ps => (reduce ps).comp (erase p)

def support (ps : List (Pivot K d)) : Set (Vec K d) :=
  {x | ∃ p ∈ ps, p.2 = x}

inductive Echelon : List (Pivot K d) → Prop
  | nil : Echelon []
  | cons {p : Pivot K d} {ps : List (Pivot K d)} :
      p.2 p.1 = 1 → (∀ u ∈ ps, u.2 p.1 = 0) → Echelon ps → Echelon (p::ps)

theorem span_mono {xs ys : List (Pivot K d)}
    (h : ∀ p ∈ xs, p ∈ ys) :
    Submodule.span K (support xs) ≤ Submodule.span K (support ys) := by
  apply Submodule.span_mono
  rintro x ⟨p, hx, rfl⟩
  exact ⟨p,h p hx,rfl⟩

theorem pivot_mem {qs : List (Pivot K d)} {p : Pivot K d} (h : p ∈ qs) :
    p.2 ∈ Submodule.span K (support qs) :=
  Submodule.subset_span ⟨p,h,rfl⟩

theorem reduce_sub_mem (ps : List (Pivot K d)) (x : Vec K d) :
    x - reduce ps x ∈ Submodule.span K (support ps) := by
  induction ps generalizing x with
  | nil => simp [reduce]
  | cons p qs ih =>
    have hhead : x - erase p x ∈ Submodule.span K (support (p::qs)) := by
      have he : x - erase p x = x p.1 • p.2 := by change x-(x-x p.1•p.2)=_; abel
      rw [he]
      exact Submodule.smul_mem _ _ (pivot_mem (List.mem_cons_self))
    have htail := span_mono (fun a ha => List.mem_cons_of_mem p ha) (ih (erase p x))
    change x - reduce qs (erase p x) ∈ _
    have eq : x-reduce qs (erase p x) =
      (x-erase p x)+(erase p x-reduce qs (erase p x)) := by abel
    exact eq ▸ Submodule.add_mem _ hhead htail

theorem Echelon.sends_pivots_zero {ps : List (Pivot K d)} (h : Echelon ps)
    {p : Pivot K d} (hp : p ∈ ps) : reduce ps p.2 = 0 := by
  induction h with
  | nil => simp at hp
  | @cons a l hn hz ht ih =>
    rcases List.mem_cons.mp hp with he | he
    · subst a
      change reduce l (p.2 - p.2 p.1 • p.2) = 0
      simp [hn]
    · change reduce l (p.2 - p.2 a.1 • a.2) = 0
      rw [hz p he,zero_smul,sub_zero]
      exact ih he

theorem Echelon.ker {ps : List (Pivot K d)} (h : Echelon ps) :
    LinearMap.ker (reduce ps) = Submodule.span K (support ps) := by
  apply le_antisymm
  · intro x hx
    have hmem := reduce_sub_mem ps x
    rw [LinearMap.mem_ker.mp hx,sub_zero] at hmem
    exact hmem
  · apply Submodule.span_le.mpr
    rintro x ⟨p,hp,rfl⟩
    exact LinearMap.mem_ker.mpr (h.sends_pivots_zero hp)

theorem zero_on (ps : List (Pivot K d)) (j : Fin d)
    (h : ∀ p ∈ ps, p.2 j = 0) (x : Vec K d) :
    reduce ps x j = x j := by
  induction ps generalizing x with
  | nil => rfl
  | cons a l ih =>
    change reduce l (erase a x) j = _
    rw [ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    change x j - x a.1 * a.2 j = _
    rw [h a List.mem_cons_self,mul_zero,sub_zero]

theorem Echelon.residual_empty {ps : List (Pivot K d)} (h : Echelon ps)
    (x : Vec K d) {p : Pivot K d} (hp : p ∈ ps) :
    reduce ps x p.1 = 0 := by
  induction h generalizing x with
  | nil => simp at hp
  | @cons a l hn hz ht ih =>
    rcases List.mem_cons.mp hp with he | he
    · subst a
      change reduce l (erase p x) p.1 = _
      rw [zero_on l _ hz]
      change x p.1 - x p.1 * p.2 p.1 = _
      rw [hn,mul_one,sub_self]
    · exact ih (erase a x) he

theorem Echelon.append_normalized {ps : List (Pivot K d)} (h : Echelon ps)
    {p : Pivot K d} (hn : p.2 p.1 = 1) (hz : ∀ a ∈ ps, p.2 a.1 = 0) :
    Echelon (ps++[p]) := by
  induction h with
  | nil => exact .cons hn (by simp) .nil
  | @cons a l ha hz' ht ih =>
    refine .cons ha ?_ (ih (fun b hb => hz b (List.mem_cons_of_mem _ hb)))
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hz' b hb
    · have hb' : b = p := by simpa using hb
      subst b
      exact hz a List.mem_cons_self

def append (ps : List (Pivot K d)) (x : Vec K d) (j : Fin d) : List (Pivot K d) :=
  ps ++ [(j, (reduce ps x j)⁻¹ • reduce ps x)]

theorem append_echelon {ps : List (Pivot K d)} (h : Echelon ps) (x : Vec K d)
    {j : Fin d} (hj : reduce ps x j ≠ 0) : Echelon (append ps x j) := by
  apply h.append_normalized
  · change (reduce ps x j)⁻¹ * reduce ps x j = 1
    exact inv_mul_cancel₀ hj
  · intro p hp
    change (reduce ps x j)⁻¹ * reduce ps x p.1 = 0
    rw [h.residual_empty x hp,mul_zero]

theorem append_span (ps : List (Pivot K d)) (x : Vec K d)
    {j : Fin d} (hj : reduce ps x j ≠ 0) :
    Submodule.span K (support (append ps x j)) =
      Submodule.span K (support ps) ⊔ Submodule.span K {x} := by
  let L := Submodule.span K (support ps)
  let T := Submodule.span K (support (append ps x j))
  let Q := Submodule.span K ({x} : Set (Vec K d))
  let y := reduce ps x
  have hdiff : x-y ∈ L := reduce_sub_mem ps x
  have hLT : L ≤ T := span_mono (fun p hp => List.mem_append_left _ hp)
  have hX : x ∈ Q := Submodule.subset_span (Set.mem_singleton x)
  have hY : y ∈ L ⊔ Q := by
    have H := Submodule.sub_mem (L ⊔ Q) ((show Q≤L⊔Q from le_sup_right) hX) ((show L≤L⊔Q from le_sup_left) hdiff)
    convert H using 1
    abel
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    rcases List.mem_append.mp hp with ho | hn
    · exact (show L≤L⊔Q from le_sup_left) (pivot_mem ho)
    · have eq : p = (j,(y j)⁻¹ • y) := by simpa [y] using hn
      rw [eq]
      exact Submodule.smul_mem _ _ hY
  · apply sup_le hLT
    apply Submodule.span_le.mpr
    intro z hz
    have eq : z=x := hz
    subst z
    have hyT : y ∈ T := by
      have hmem : (y j)⁻¹ • y ∈ T :=
        pivot_mem (p := (j,(y j)⁻¹ • y)) (List.mem_append_right _ (List.mem_cons_self))
      have H := Submodule.smul_mem T (y j) hmem
      rw [smul_smul,mul_inv_cancel₀ hj,one_smul] at H
      exact H
    have H := Submodule.add_mem T (hLT hdiff) hyT
    rwa [sub_add_cancel] at H

variable [DecidableEq K]

def choose (x : Vec K d) : Option (Fin d) :=
  (List.finRange d).find? (fun j => x j != 0)

theorem choose_some {x : Vec K d} {j : Fin d} (h : choose x = some j) : x j ≠ 0 := by
  have hs := List.find?_some h
  exact fun eq => by simp [eq] at hs

theorem choose_none {x : Vec K d} (h : choose x = none) : x = 0 := by
  funext j
  have hs := List.find?_eq_none.mp h j (List.mem_finRange _)
  simpa using hs

structure State (K : Type) (d N : ℕ) where
  pivots : List (Pivot K d)
  labels : Finset (Fin N)

def initial {N : ℕ} : State K d N := ⟨[],∅⟩

def step {N : ℕ} (v : Fin N → Vec K d) (s : State K d N) (i : Fin N) : State K d N :=
  match choose (reduce s.pivots (v i)) with
  | none => s
  | some j => ⟨append s.pivots (v i) j, insert i s.labels⟩

structure Invariant {N : ℕ} (v : Fin N → Vec K d) (s : State K d N) : Prop where
  echelon : Echelon s.pivots
  independent : LinearIndepOn K v (s.labels : Set (Fin N))
  spans : Submodule.span K (support s.pivots) = Submodule.span K (v '' (s.labels : Set (Fin N)))

omit [DecidableEq K] in
theorem start {N : ℕ} (v : Fin N → Vec K d) : Invariant v initial := by
  refine ⟨.nil, by simp [initial],?_⟩
  simp [initial,support]

theorem advance {N : ℕ} (v : Fin N → Vec K d) (s : State K d N) (i : Fin N)
    (h : Invariant v s) :
    Invariant v (step v s i) ∧ s.labels ⊆ (step v s i).labels ∧
      v i ∈ Submodule.span K (v '' ((step v s i).labels : Set (Fin N))) := by
  unfold step
  split
  · rename_i eq
    have hc := choose_none eq
    refine ⟨h,fun _ h' => h',?_⟩
    rw [← h.spans,← h.echelon.ker]
    exact LinearMap.mem_ker.mpr hc
  · rename_i j eq
    have hn := choose_some eq
    have hB : v i ∉ Submodule.span K (v '' (s.labels : Set (Fin N))) := by
      rw [← h.spans,← h.echelon.ker,LinearMap.mem_ker]
      exact fun h0 => hn (congrFun h0 j)
    have hne : i ∉ (s.labels : Set (Fin N)) := fun hi => hB (Submodule.subset_span ⟨i, hi, rfl⟩)
    refine ⟨⟨append_echelon h.echelon _ hn, ?_, ?_⟩,
      Finset.subset_insert _ _, Submodule.subset_span ⟨i,Finset.mem_insert_self _ _,rfl⟩⟩
    · rw [Finset.coe_insert]
      exact (linearIndepOn_insert hne).mpr ⟨h.independent,hB⟩
    · rw [append_span _ _ hn,h.spans,Finset.coe_insert,Set.image_insert_eq,Submodule.span_insert]
      exact sup_comm _ _

def run {N : ℕ} (v : Fin N → Vec K d) (todo : List (Fin N)) (s : State K d N) :=
  todo.foldl (step v) s

theorem run_valid {N : ℕ} (v : Fin N → Vec K d) (todo : List (Fin N)) (s : State K d N)
    (h : Invariant v s) :
    Invariant v (run v todo s) ∧ s.labels ⊆ (run v todo s).labels ∧
      ∀ i ∈ todo, v i ∈ Submodule.span K (v '' ((run v todo s).labels : Set (Fin N))) := by
  induction todo generalizing s with
  | nil => exact ⟨h,fun _ hh => hh,by simp⟩
  | cons i todo ih =>
    obtain ⟨hstep,hm,hrow⟩ := advance v s i h
    obtain ⟨hvalid,hn,hw⟩ := ih _ hstep
    refine ⟨hvalid,Finset.Subset.trans hm hn,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hi
    · exact Submodule.span_mono (Set.image_mono hn) hrow
    · exact hw j hi

def select {N : ℕ} (v : Fin N → Vec K d) : Finset (Fin N) :=
  (run v (List.finRange N) initial).labels

theorem select_independent {N : ℕ} (v : Fin N → Vec K d) :
    LinearIndepOn K v (select v : Set (Fin N)) :=
  (run_valid v (List.finRange N) initial (start v)).1.independent

theorem select_spans {N : ℕ} (v : Fin N → Vec K d) :
    Submodule.span K (v '' (select v : Set (Fin N))) = Submodule.span K (Set.range v) := by
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨a, _, rfl⟩; exact ⟨a,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (run_valid v (List.finRange N) initial (start v)).2.2 a (List.mem_finRange _)

theorem selected_minor {N : ℕ} (M : Matrix (Fin N) (Fin d) K)
    (h : LinearIndependent K M.col) :
    ∃ p : Fin d → Fin N, Function.Injective p ∧
      (∀ i, p i ∈ select M.row) ∧ (M.submatrix p id).det ≠ 0 := by
  classical
  let S := select M.row
  have hi := select_independent M.row
  have hD : Module.finrank K (Submodule.span K (M.row '' (S : Set (Fin N)))) = S.card := by
    rw [← Set.range_domRestrict]
    change Module.finrank K (Submodule.span K (Set.range (fun j : (S : Set (Fin N)) => M.row j))) = _
    rw [finrank_span_eq_card hi]
    simp [S]
  have hS : S.card = d := calc
    _ = Module.finrank K (Submodule.span K (M.row '' (S : Set (Fin N)))) := hD.symm
    _ = M.rank := by rw [show Submodule.span K (M.row '' (S : Set (Fin N))) = _ from select_spans M.row,
                        Matrix.rank_eq_finrank_span_row]
    _ = _ := by rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card h,Fintype.card_fin]
  let e : Fin d ≃ (S : Set (Fin N)) := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let p : Fin d → Fin N := Subtype.val ∘ e
  refine ⟨p,Subtype.val_injective.comp e.injective,fun i => (e i).property,?_⟩
  let A := M.submatrix p id
  have hA : LinearIndependent K (Matrix.transpose A).col := hi.comp e e.injective
  have hu : IsUnit (Matrix.transpose A) := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hA)
  have hd := isUnit_iff_ne_zero.mp ((Matrix.transpose A).isUnit_iff_isUnit_det.mp hu)
  simpa only [Matrix.det_transpose] using hd

end WMI.TensorPrune.Eliminate
