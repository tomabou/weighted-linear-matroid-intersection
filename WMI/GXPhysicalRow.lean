import WMI.GXPhysical

/-!
# Left static exchange over the actual free slots

An index into the left dictionary names either an ordinary label
or a retired singleton. The shadow slot has no incoming arc, even if
its stored dictionary column is nonzero. Its packed serial may use a
neutral price. This loop needs neither a relabelling of columns nor
a permutation of the packed field planes.
-/
namespace WMI.GX.Net.Physical
open WMI.GX.Dist WMI.GX.Bits WMI.RAM Lane Lane.Stream

variable {E K : Type} [Field K] {r Δ b a c₁ da dc base : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {z : Layout (E ⊕ Fin r) E K r}
variable {labels : List E} {i : Fin r} {e j : E} {v : V E r}
variable {d : V E r → ℕ}

theorem unmatched₀ (hb : z.basic = s.b₀) (e₀ : z.free j = .inl e) : ¬matched s e := by
  rintro ⟨i,hi⟩
  exact z.disjoint i j ((congrFun hb i).trans (hi.trans e₀.symm))

theorem unmatched₁ (hb : z.basic = s.b₁) (e₀ : z.free j = .inl e) : ¬matched s e := by
  rintro ⟨i,hi⟩
  have h := s.aligned i
  rw [hi] at h
  have he : s.b₁ (s.ρ i) = .inl e := by
    generalize s.b₁ (s.ρ i) = u at h ⊢
    cases h
    rfl
  exact z.disjoint (s.ρ i) j ((congrFun hb _).trans (he.trans e₀.symm))

variable [DecidableEq E] [DecidableEq K]

theorem left_changed (hl : ∀ e, e ∈ labels)
    (h : sweep (rows s x y labels (false,s.b₀ i)) d v ≠ d v) :
    ∃ e, v = (false,.inl e) ∧ ¬matched s e := by
  obtain ⟨a,ha,rfl⟩ := Wave.moved h
  obtain ⟨hs,hu⟩ := (rows_source hl _ _).mp ha
  rw [mem_edges hl] at hs
  cases hs with
  | left e _ hm _ => exact ⟨e,rfl,hm⟩
  | forward e hm => exact False.elim (hm ⟨i,(congrArg Prod.snd hu).symm⟩)
  | right => cases hu
  | back => cases hu

theorem right_changed (hl : ∀ e, e ∈ labels) (hm : ¬matched s e)
    (h : sweep (rows s x y labels (true,.inl e)) d v ≠ d v) :
    ∃ i, v = (true,s.b₁ i) := by
  obtain ⟨a,ha,rfl⟩ := Wave.moved h
  obtain ⟨hs,hu⟩ := (rows_source hl _ _).mp ha
  rw [mem_edges hl] at hs
  cases hs with
  | right _ i => exact ⟨i,rfl⟩
  | back f hf =>
    have he : f=e := Sum.inl.inj (congrArg Prod.snd hu)
    exact False.elim (hm (he ▸ hf))
  | left => cases hu
  | forward => cases hu

def observed (x : Labels E r) (u : E ⊕ Fin r) := if u.isLeft then x u else 0

theorem left_free (hl : ∀ e, e ∈ labels) (hb : z.basic = s.b₀) (ha : z.A = s.A₀)
    (d : V E r → ℕ) (i : Fin r) (j : E) :
    sweep (rows s x y labels (false,s.b₀ i)) d (false,z.free j) =
      if (z.free j).isLeft ∧ z.grid i j ≠ 0 then
        min (d (false,s.b₀ i)+(x (s.b₀ i)-observed x (z.free j)).toNat) (d (false,z.free j))
      else d (false,z.free j) := by
  cases he : z.free j with
  | inl e =>
    have hg : z.grid i j = s.A₀ i (.inl e) := by
      change z.A i (z.free j) = _
      rw [ha,he]
    simp [row_left hl,unmatched₀ hb he,hg,observed]
  | inr k =>
    simp only [Sum.isLeft_inr,Bool.false_eq_true,false_and,ite_false]
    by_contra h
    obtain ⟨e,hv,_⟩ := left_changed hl h
    cases hv

variable {hb : 0 < b} {codec : WMI.Packed.Codec K} {st : State b}

theorem column (hp : Prices c s x y Δ) (hl : ∀ e, e ∈ labels)
    (hz : z.basic = s.b₀) (ha : z.A = s.A₀)
    (cap : ∀ v, d v ≤ 5*r+1)
    (fit : endAddr base (packets labels.length b) (planes r) < 2^b)
    (h : Inputs st base (packets labels.length b) (planes r) a c₁ da dc)
    (image : ∀ j, ∀ hj : j < labels.length,
      let u := z.free labels[j]
      Packet (layout false fit) st hb a c₁ da dc j codec (z.grid i labels[j]) u.isLeft
        (x ∘ s.b₀) i (observed x u) (d (false,s.b₀ i)) (d (false,u))) :
    let d' := sweep (rows s x y labels (false,s.b₀ i)) d
    ∃ t, Exec (maskedCode false) st (Stream.total r (packets labels.length b)) t ∧
      Preserved st t ∧
      (∀ addr : Word b, addr.val < base ∨ endAddr base (packets labels.length b) (planes r) ≤ addr.val →
        t.mem addr = st.mem addr) ∧
      ∀ j, ∀ hj : j < labels.length,
        At (layout false fit) t hb j 103 (d' (false,z.free labels[j])) := by
  obtain ⟨u,t,run,_,_,reg,fr,out,sw,done⟩ := maskedRow false fit h
  refine ⟨t,run,reg,mask_frame fit fr sw,?_⟩
  intro j hj
  rw [left_free hl hz ha]
  apply (image j hj).answer fit (packet hb hj) (cap _) (cap _) _ fr out done
  intro he hn
  change z.A i (z.free labels[j]) ≠ 0 at hn
  cases h₀ : z.free labels[j] with
  | inl e =>
    rw [ha,h₀] at hn
    exact hp.left i e hn
  | inr k =>
    rw [h₀] at he
    cases he

end WMI.GX.Net.Physical
