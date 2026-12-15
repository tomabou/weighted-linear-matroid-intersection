import WMI.GXReorder
import WMI.GXFrontBill

/-!
# Four physical distance segments for the static graph

In each orientation, scan the basic slots and then the free slots
of the current permutation. Thus left exchange rows share exactly the
left free array, and right exchange rows share exactly the right basic
array. There are no duplicate logical vertices or dummy holes.
-/
namespace WMI.GX.Net.Physical
open WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} [Field K] {r b : ℕ} {labels : List E}
variable {z z₀ z₁ : Layout (E ⊕ Fin r) E K r}

def slots (z : Layout (E ⊕ Fin r) E K r) (labels : List E) :=
  (List.finRange r).map z.basic ++ labels.map z.free

def order (z₀ z₁ : Layout (E ⊕ Fin r) E K r) (labels : List E) : List (V E r) :=
  (slots z₀ labels).map (false,·) ++ (slots z₁ labels).map (true,·)

omit [Field K] in
theorem coverage (z : Layout (E ⊕ Fin r) E K r) (hl : ∀ e, e ∈ labels)
    (u : E ⊕ Fin r) : u ∈ slots z labels := by
  obtain ⟨i|j,rfl⟩ := z.labels.surjective u
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨j,hl _,rfl⟩)

omit [Field K] in
theorem distinct (z : Layout (E ⊕ Fin r) E K r) (nd : labels.Nodup) :
    (slots z labels).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map
    (fun _ _ e => Sum.inl.inj (z.labels.injective e)),nd.map
    (fun _ _ e => Sum.inr.inj (z.labels.injective e)),?_⟩
  intro u hu v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact z.disjoint i j

omit [Field K] in
theorem perm (z₀ z₁ : Layout (E ⊕ Fin r) E K r) (hl : ∀ e, e ∈ labels)
    (nd : labels.Nodup) : (order z₀ z₁ labels).Perm (vertices labels r) := by
  have hnd : (order z₀ z₁ labels).Nodup := by
    refine List.nodup_append.mpr ⟨(distinct z₀ nd).map (by simp [Function.Injective]),
      (distinct z₁ nd).map (by simp [Function.Injective]),?_⟩
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    simp
  apply (List.perm_ext_iff_of_nodup hnd (vertices_distinct nd r)).mpr
  rintro ⟨i,v⟩
  cases i <;> simp [order,coverage _ hl,vertices_cover hl]

variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} [DecidableEq E] [DecidableEq K]

def physicalWaves (s : c.At) (x y : Labels E r)
    (z₀ z₁ : Layout (E ⊕ Fin r) E K r) (labels : List E) :=
  Wave.search (5*r+1) (initial s) (order z₀ z₁ labels) (rows s x y labels) r

theorem same {Δ : ℕ} (hp : Prices c s x y Δ)
    (z₀ z₁ : Layout (E ⊕ Fin r) E K r) (hl : ∀ e, e ∈ labels) (nd : labels.Nodup) :
    let a := physicalWaves s x y z₀ z₁ labels
    let d := shortWaves s x y labels
    a.2 = d.2 ∧ List.Forall₂ List.Perm a.1 d.1 := by
  rw [sameWaves hp hl]
  exact Wave.reorder (perm _ _ hl nd)
    (fun v e he => ((rows_source hl v e).mp he).2) _ _ _

theorem metered {Δ : ℕ} (hp : Prices c s x y Δ)
    (z₀ z₁ : Layout (E ⊕ Fin r) E K r) (hl : ∀ e, e ∈ labels) (nd : labels.Nodup) :
    let a := (physicalWaves s x y z₀ z₁ labels).1
    let d := (shortWaves s x y labels).1
    a.length = d.length ∧ a.flatten.length = d.flatten.length ∧
      maskedCharge s a.flatten labels.length b = maskedCharge s d.flatten labels.length b := by
  intro a d
  obtain ⟨len,p⟩ := Wave.merged (same hp z₀ z₁ hl nd).2
  have h₀ : (leftCalls s a.flatten).length = (leftCalls s d.flatten).length :=
    (p.filter _).length_eq
  have h₁ : (rightCalls a.flatten).length = (rightCalls d.flatten).length :=
    (p.filter _).length_eq
  exact ⟨len,p.length_eq,by rw [maskedCharge,maskedCharge,h₀,h₁]⟩

end WMI.GX.Net.Physical
