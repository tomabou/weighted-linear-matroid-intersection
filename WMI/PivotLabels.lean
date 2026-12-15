import WMI.GXLayout
import WMI.PivotPolicy

/-!
# Updating both slot maps at an actual GX exchange

A forward table maps physical slots to permanent tags. Its inverse maps
tags back to slots. The basis and free slots are consecutive in the first
table. One exchange updates exactly four memory cells, with no scan or
field operation.
-/
namespace WMI.PivotCache.Labels

open WMI.RAM

variable {b r n : Nat} {s t : State b} {a u : Nat}

def slot : Fin r ⊕ Fin n → Nat
  | .inl i => i.val
  | .inr j => r+j.val

theorem slot_lt (x : Fin r ⊕ Fin n) : slot x < r+n := by
  cases x with
  | inl i => exact i.isLt.trans_le (Nat.le_add_right _ _)
  | inr j => exact Nat.add_lt_add_left j.isLt _

theorem slot_inj : Function.Injective (slot (r := r) (n := n)) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr j => have hx := i.isLt; change i.val = r+j.val at h; omega
  | inr i =>
    cases y with
    | inl j => have hx := j.isLt; change r+i.val = j.val at h; omega
    | inr j =>
      change r+i.val = r+j.val at h
      exact congrArg Sum.inr (Fin.ext (by omega))

structure Bounds (a u r n b : Nat) : Prop where
  lo : a+(r+n) ≤ u
  hi : u+(r+n) ≤ 2^b

structure Image (s : State b) (a u : Nat) (p : Fin r ⊕ Fin n ≃ Fin (r+n)) : Prop where
  bound : Bounds a u r n b
  fwd : ∀ x, s.mem (word b (a+slot x)) = word b (p x).val
  inv : ∀ x, s.mem (word b (u+(p x).val)) = word b (slot x)

structure Args (s : State b) (a u : Nat) (i : Fin r) (j : Fin n) : Prop where
  labels : s.reg 100 = word b a
  inverse : s.reg 101 = word b u
  rows : s.reg 102 = word b r
  leaving : s.reg 103 = word b i.val
  entering : s.reg 104 = word b j.val

/-- Compute slot addresses, read old labels before either write, then
write the two forward and two inverse cells. 11 scalar instructions. -/
def exchange : List Op :=
  [.alu .add 105 100 103, .alu .add 110 102 104, .alu .add 106 100 110,
   .load 107 105, .load 108 106, .store 105 108, .store 106 107,
   .alu .add 109 101 107, .store 109 110, .alu .add 109 101 108, .store 109 103]

private theorem add (x y : Nat) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.add_mod]

private theorem direct {i : Fin r} {j : Fin n} {p : Fin r ⊕ Fin n ≃ Fin (r+n)}
    (g : Args s a u i j) (h : Image s a u p) :
    ∃ t, Exec (block exchange) s 11 t ∧
      t.mem = ((((s.write (word b (a+slot (.inl i : Fin r ⊕ Fin n))) (word b (p (.inr j)).val)).write (word b (a+slot (.inr j : Fin r ⊕ Fin n))) (word b (p (.inl i)).val)).write (word b (u+(p (.inl i)).val)) (word b (slot (.inr j : Fin r ⊕ Fin n)))).write (word b (u+(p (.inr j)).val)) (word b (slot (.inl i : Fin r ⊕ Fin n)))).mem ∧
      (∀ z : Reg, z.val < 105 ∨ 110 < z.val → t.reg z = s.reg z) := by
  let t := execute exchange s
  refine ⟨t, block_exec exchange _, ?_, ?_⟩
  · let ax := Bin.eval .add (s.reg 100) (s.reg 103)
    let y := Bin.eval .add (s.reg 102) (s.reg 104)
    let ay := Bin.eval .add (s.reg 100) y
    let X := s.mem ax
    let Y := s.mem ay
    have hx : ax = word b (a+slot (.inl i : Fin r ⊕ Fin n)) := by
      unfold ax; rw [g.labels,g.leaving,add]; rfl
    have hy : y = word b (slot (.inr j : Fin r ⊕ Fin n)) := by
      unfold y; rw [g.rows,g.entering,add]; rfl
    have hz : ay = word b (a+slot (.inr j : Fin r ⊕ Fin n)) := by
      unfold ay; rw [g.labels,hy,add]
    have hX : X = word b (p (.inl i)).val := by unfold X; rw [hx]; exact h.fwd _
    have hY : Y = word b (p (.inr j)).val := by unfold Y; rw [hz]; exact h.fwd _
    change ((((s.write ax Y).write ay X).write (Bin.eval .add (s.reg 101) X) y).write (Bin.eval .add (s.reg 101) Y) (s.reg 103)).mem = _
    rw [g.inverse,g.leaving,hx,hy,hz,hX,hY,add,add]
    rfl
  · intro z hz
    have dif (k : Reg) (ha : 105 ≤ k.val) (hb : k.val ≤ 110) : z ≠ k := by
      intro hh; subst z; omega
    simp only [t,exchange,execute_cons,execute_nil,Op.exec,State.write_reg]
    repeat first
      | rw [State.write_reg]
      | rw [State.put_ne _ _ (dif _ (by decide) (by decide))]

open WMI.PivotCache.Layout (addr_diff)

theorem exchange_exec {i : Fin r} {j : Fin n} {p : Fin r ⊕ Fin n ≃ Fin (r+n)}
    (g : Args s a u i j) (h : Image s a u p) :
    ∃ t, Exec (block exchange) s 11 t ∧
      Image t a u ((Equiv.swap (.inl i) (.inr j)).trans p) ∧
      (∀ z : Reg, z.val < 105 ∨ 110 < z.val → t.reg z = s.reg z) ∧
      (∀ z : Word b, (∀ x : Fin r ⊕ Fin n, z ≠ word b (a+slot x)) →
        (∀ x : Fin (r+n), z ≠ word b (u+x.val)) → t.mem z = s.mem z) := by
  let iv : Fin r ⊕ Fin n := .inl i
  let jv : Fin r ⊕ Fin n := .inr j
  obtain ⟨t,he,hm,hr⟩ := direct g h
  change t.mem = ((((s.write (word b (a+slot iv)) (word b (p jv).val)).write (word b (a+slot jv)) (word b (p iv).val)).write (word b (u+(p iv).val)) (word b (slot jv))).write (word b (u+(p jv).val)) (word b (slot iv))).mem at hm
  have lo := h.bound.lo
  have hi := h.bound.hi
  have disj (x : Fin r ⊕ Fin n) (y : Fin (r+n)) :
      word b (a+slot x) ≠ word b (u+y.val) := by
    have := slot_lt x
    have := y.isLt
    exact addr_diff (by omega) (by omega) (by omega)
  have fw {x y : Fin r ⊕ Fin n} (hh : x ≠ y) : word b (a+slot x) ≠ word b (a+slot y) := by
    have := slot_lt x; have := slot_lt y
    have hn : slot x ≠ slot y := fun h' => hh (slot_inj h')
    exact addr_diff (by omega) (by omega) (by omega)
  have inv {x y : Fin r ⊕ Fin n} (hh : x ≠ y) :
      word b (u+(p x).val) ≠ word b (u+(p y).val) := by
    have := (p x).isLt; have := (p y).isLt
    have hn : (p x).val ≠ (p y).val := fun he => hh (p.injective (Fin.ext he))
    exact addr_diff (by omega) (by omega) (by omega)
  have sep : iv ≠ jv := by change (Sum.inl i : Fin r ⊕ Fin n) ≠ Sum.inr j; simp
  refine ⟨t,he,⟨h.bound,?_,?_⟩,hr,?_⟩
  · intro x
    rw [hm,State.write_ne _ _ (disj x (p jv)),State.write_ne _ _ (disj x (p iv))]
    change _ = word b (p (Equiv.swap iv jv x)).val
    by_cases h₁ : x = iv
    · subst x
      rw [Equiv.swap_apply_left,State.write_ne _ _ (fw sep),State.write_eq]
    · by_cases h₂ : x = jv
      · subst x
        rw [Equiv.swap_apply_right,State.write_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,State.write_ne _ _ (fw h₂),
          State.write_ne _ _ (fw h₁)]
        exact h.fwd x
  · intro x
    change t.mem (word b (u+(p (Equiv.swap iv jv x)).val)) = word b (slot x)
    rw [hm]
    by_cases h₁ : x = iv
    · subst x
      rw [Equiv.swap_apply_left,State.write_eq]
    · by_cases h₂ : x = jv
      · subst x
        rw [Equiv.swap_apply_right,State.write_ne _ _ (inv sep),State.write_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,State.write_ne _ _ (inv h₂),
          State.write_ne _ _ (inv h₁),State.write_ne _ _ (disj jv (p x)).symm,
          State.write_ne _ _ (disj iv (p x)).symm]
        exact h.inv x
  · intro z h₁ h₂
    rw [hm,State.write_ne _ _ (h₂ (p jv)),State.write_ne _ _ (h₂ (p iv)),
      State.write_ne _ _ (h₁ jv),State.write_ne _ _ (h₁ iv)]

variable {K : Type} [Field K]

theorem layout_swap {i : Fin r} {j : Fin n}
    (z : WMI.GX.Layout (Fin (r+n)) (Fin n) K r)
    (g : Args s a u i j) (h : Image s a u z.labels) :
    ∃ t, Exec (block exchange) s 11 t ∧ Image t a u (z.swap i j).labels := by
  obtain ⟨t,run,post,_,_⟩ := exchange_exec g h
  exact ⟨t,run,post⟩

end WMI.PivotCache.Labels
