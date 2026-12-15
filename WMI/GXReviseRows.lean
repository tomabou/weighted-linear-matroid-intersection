import WMI.GXRevise
import WMI.GXStatic

/-!
# The two static exchange operations on bit-sliced RAM

A left basic slot acts on a free-label packet. A free right label
acts on a basic-slot packet. The same code realizes the corresponding
coordinates of the actual adjacency row sweep on both sides.
-/
namespace WMI.GX.Dist
variable {U : Type} [DecidableEq U] {fs : List (Edge U)} {u v : U} {d : U → ℕ}

theorem anchor_unchanged (a : Edge U) : relax d a a.src = d a.src := by
  by_cases he : a.src=a.dst
  · unfold relax
    rw [he,Function.update_self,min_eq_left (Nat.le_add_right _ _)]
  · rw [relax,Function.update_of_ne he]

theorem row_floor {k : ℕ} (src : ∀ a ∈ fs, a.src = u)
    (atv : ∀ a ∈ fs, a.dst = v → a.len = k) :
    min (d u + k) (d v) ≤ sweep fs d v := by
  induction fs generalizing d with
  | nil => exact min_le_right _ _
  | cons a fs ih =>
    have ha := src a (by simp)
    have h : relax d a u = d u := by rw [←ha,anchor_unchanged]
    apply le_trans _ (ih (d:=relax d a) (fun e he => src _ (by simp [he]))
      (fun e he => atv _ (by simp [he])))
    rw [h]
    by_cases hv : v = a.dst
    · have he := atv a (by simp) hv.symm
      rw [hv,relax,Function.update_self,he,ha]
      exact le_min (min_le_left _ _) (min_comm _ _).le
    · rw [relax,Function.update_of_ne hv]

theorem single_row {k : ℕ} {P : Prop} [Decidable P] (src : ∀ a ∈ fs, a.src = u)
    (atv : ∀ a ∈ fs, a.dst = v → a.len = k) (live : (∃ a ∈ fs, a.dst = v) ↔ P) :
    sweep fs d v = if P then min (d u+k) (d v) else d v := by
  split
  next hp =>
    obtain ⟨a,ha,hd⟩ := live.mpr hp
    have h := sweep_edge d a ha
    rw [src _ ha,atv _ ha hd,hd] at h
    exact le_antisymm (le_min h (sweep_le _ _ _)) (row_floor src atv)
  next hp =>
    by_contra hn
    exact hp (live.mp (Wave.moved hn))
end WMI.GX.Dist

namespace WMI.GX.Net
open WMI.GX.Dist WMI.GX.Bits WMI.RAM

variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r} {labels : List E}
variable [DecidableEq E] [DecidableEq K]

theorem row_left (hl : ∀ e, e ∈ labels) (i : Fin r) (e : E) (d : V E r → ℕ) :
    sweep (rows s x y labels (false,s.b₀ i)) d (false,.inl e) =
      if ¬matched s e ∧ s.A₀ i (.inl e) ≠ 0 then
        min (d (false,s.b₀ i)+(x (s.b₀ i)-x (.inl e)).toNat) (d (false,.inl e))
      else d (false,.inl e) := by
  have pair (a : Edge (V E r)) (ha : a ∈ rows s x y labels (false,s.b₀ i))
      (hd : a.dst = (false,.inl e)) :
      a = left s x i e ∧ ¬matched s e ∧ s.A₀ i (.inl e) ≠ 0 := by
    obtain ⟨hm,hsrc⟩ := (rows_source hl _ _).mp ha
    rw [mem_edges hl] at hm
    cases hm with
    | left f j hf hn =>
      have inj : Function.Injective s.b₀ := CommonBasis.injective ⟨s.left.basis,s.left.basis⟩
      have hj : j=i := inj (congrArg Prod.snd hsrc)
      have he : f=e := Sum.inl.inj (congrArg Prod.snd hd)
      subst j f
      exact ⟨rfl,hf,hn⟩
    | back => cases hsrc
    | forward => cases hd
    | right => cases hsrc
  apply single_row (fun a ha => ((rows_source hl _ _).mp ha).2)
  · intro a ha hd; rw [(pair _ ha hd).1];rfl
  · constructor
    · rintro ⟨a,ha,hd⟩; exact (pair _ ha hd).2
    · rintro ⟨hm,hn⟩
      exact ⟨_,(rows_source hl _ _).mpr ⟨(mem_edges hl _).mpr (.left e i hm hn),rfl⟩,rfl⟩

theorem row_right (hl : ∀ e, e ∈ labels) (i : Fin r) (e : E) (d : V E r → ℕ) :
    sweep (rows s x y labels (true,.inl e)) d (true,s.b₁ i) =
      if ¬matched s e ∧ s.A₁ i (.inl e) ≠ 0 then
        min (d (true,.inl e)+(y (s.b₁ i)-y (.inl e)).toNat) (d (true,s.b₁ i))
      else d (true,s.b₁ i) := by
  have pair (a : Edge (V E r)) (ha : a ∈ rows s x y labels (true,.inl e))
      (hd : a.dst = (true,s.b₁ i)) :
      a = right s y i e ∧ ¬matched s e ∧ s.A₁ i (.inl e) ≠ 0 := by
    obtain ⟨hm,hsrc⟩ := (rows_source hl _ _).mp ha
    rw [mem_edges hl] at hm
    cases hm with
    | right f j hf hn =>
      have inj : Function.Injective s.b₁ := CommonBasis.injective ⟨s.right.basis,s.right.basis⟩
      have hj : j=i := inj (congrArg Prod.snd hd)
      have he : f=e := Sum.inl.inj (congrArg Prod.snd hsrc)
      subst j f
      exact ⟨rfl,hf,hn⟩
    | back => cases hd
    | forward => cases hsrc
    | left => cases hsrc
  apply single_row (fun a ha => ((rows_source hl _ _).mp ha).2)
  · intro a ha hd; rw [(pair _ ha hd).1];rfl
  · constructor
    · rintro ⟨a,ha,hd⟩; exact (pair _ ha hd).2
    · rintro ⟨hm,hn⟩
      exact ⟨_,(rows_source hl _ _).mpr ⟨(mem_edges hl _).mpr (.right e i hm hn),rfl⟩,rfl⟩

namespace Lane
variable {b Δ : ℕ} {st : State b} {P : Reg → ℕ}

theorem execute_left (h : ABI st P (planes r)) (price : Prices c s x y Δ)
    (hl : ∀ e, e ∈ labels) (d : V E r → ℕ) (cap : ∀ v, d v ≤ 5*r+1) (i : Fin r) :
    ∃ t, Exec revise st (bill (planes r)) t ∧ ABI t P (planes r) ∧ Stable st t P (planes r) ∧
    ∀ (j : Fin b) (e : E),
      Bits.Lane st (P 100) (planes r) j (serial (x ∘ s.b₀) (x (s.b₀ i))) →
      Bits.Lane st (P 101) (planes r) j (d (false,s.b₀ i)) →
      Bits.Lane st (P 102) (planes r) j (serial (x ∘ s.b₀) (x (.inl e))) →
      Bits.Lane st (P 103) (planes r) j (d (false,.inl e)) →
      (bit (st.reg 107) j ↔ ¬matched s e ∧ s.A₀ i (.inl e) ≠ 0) →
      Bits.Lane t (P 103) (planes r) j
        (sweep (rows s x y labels (false,s.b₀ i)) d (false,.inl e)) := by
  obtain ⟨t,run,img,stb,hf⟩ := execute_price h
  refine ⟨t,run,img,stb,?_⟩
  intro j e a t f o mask
  have q := hf j (x ∘ s.b₀) i (x (.inl e)) _ _ a t f o
    (fun he => price.left i e (mask.mp he).2) (cap _) (cap _)
  rw [row_left hl]
  simpa only [mask,Function.comp_apply] using q

theorem execute_right (h : ABI st P (planes r)) (price : Prices c s x y Δ)
    (hl : ∀ e, e ∈ labels) (d : V E r → ℕ) (cap : ∀ v, d v ≤ 5*r+1) (e : E) :
    ∃ t, Exec revise st (bill (planes r)) t ∧ ABI t P (planes r) ∧ Stable st t P (planes r) ∧
    ∀ (j : Fin b) (i : Fin r),
      Bits.Lane st (P 100) (planes r) j (serial (y ∘ s.b₁) (y (s.b₁ i))) →
      Bits.Lane st (P 101) (planes r) j (d (true,.inl e)) →
      Bits.Lane st (P 102) (planes r) j (serial (y ∘ s.b₁) (y (.inl e))) →
      Bits.Lane st (P 103) (planes r) j (d (true,s.b₁ i)) →
      (bit (st.reg 107) j ↔ ¬matched s e ∧ s.A₁ i (.inl e) ≠ 0) →
      Bits.Lane t (P 103) (planes r) j
        (sweep (rows s x y labels (true,.inl e)) d (true,s.b₁ i)) := by
  obtain ⟨t,run,img,stb,hf⟩ := execute_price h
  refine ⟨t,run,img,stb,?_⟩
  intro j i a t f o mask
  have q := hf j (y ∘ s.b₁) i (y (.inl e)) _ _ a t f o
    (fun he => price.right i e (mask.mp he).2) (cap _) (cap _)
  rw [row_right hl]
  simpa only [mask,Function.comp_apply] using q

end Lane
end WMI.GX.Net
