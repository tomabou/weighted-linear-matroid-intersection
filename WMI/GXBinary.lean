import WMI.GXPivot
import WMI.Reference

/-!
# Refinement of the executable XOR pivot

A concrete dictionary stores only permanent columns. The ghost dictionary
also tracks parallel singletons: they occupy basis slots but can never be
requested as entering columns. No constraint is placed on bits above rank.
-/

namespace WMI.GX

open WMI.Reference

variable {E K : Type} [Field K] {r n : ℕ}

def digit (z : Bool) : K := if z then 1 else 0

theorem digit_xor [CharP K 2] (x y : Bool) :
    digit (x ^^ y) = (digit x : K) + digit y := by
  have h : (1 : K) + 1 = 0 := by
    rw [one_add_one_eq_two]
    simpa using (CharP.cast_eq_zero K 2)
  cases x <;> cases y <;> simp [digit, h]

theorem bit_pivot [CharP K 2] (z v : ℕ) (i j : Fin r) :
    (digit ((if z.testBit i.val then z ^^^ (v ^^^ (1 <<< i.val)) else z).testBit j.val) : K) =
    digit (z.testBit j.val) +
      ((if j = i then 1 else 0) - digit (v.testBit j.val)) * digit (z.testBit i.val) := by
  have h : (1 : K) + 1 = 0 := by
    rw [one_add_one_eq_two]
    simpa using (CharP.cast_eq_zero K 2)
  have hn : -(digit (v.testBit j.val) : K) = digit (v.testBit j.val) := by
    cases v.testBit j.val <;> simp [digit, neg_eq_iff_add_eq_zero, h]
  have he : (digit (decide (i.val = j.val)) : K) = if j = i then 1 else 0 := by
    simp [digit, Fin.ext_iff, eq_comm]
  split
  next hi =>
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow,
      digit_xor, digit_xor, he, hi, sub_eq_add_neg, hn]
    simp only [show (digit true : K) = 1 from rfl, mul_one]
    rw [add_comm (digit (v.testBit j.val) : K)]
  next hi =>
    have hz : z.testBit i.val = false := Bool.eq_false_iff.mpr hi
    simp [hz, digit]

/-- The stored indices are permanent IDs followed by singleton IDs,
described by arbitrary injective tags satisfying this layout. -/
structure Stored (d : Reference.Dictionary) (tag : E → ℕ) (ordinary : Fin n → E)
    (b : Fin r → E) (A : Matrix (Fin r) E K) : Prop where
  injective : Function.Injective tag
  ids : ∀ k, tag (ordinary k) = k.val
  rows : d.basis.size = r
  width : d.col.size = n
  slots : ∀ i, d.basis[i.val]! = tag (b i)
  table : ∀ i k, A i (ordinary k) = digit (d.entry i.val k.val)

variable {d : Reference.Dictionary} {tag : E → ℕ} {ordinary : Fin n → E}
variable {D A : Matrix (Fin r) E K} {b : Fin r → E}

theorem Stored.slot (hs : Stored d tag ordinary b A) (hd : Dictionary D b A)
    (i : Fin r) : d.slot? (tag (b i)) = some i.val := by
  unfold Reference.Dictionary.slot?
  rw [List.find?_range_eq_some]
  refine ⟨by simp [hs.slots i], by simp [hs.rows], ?_⟩
  intro j hj
  let t : Fin r := ⟨j, hj.trans i.isLt⟩
  have hb : Function.Injective b := (show CommonBasis D D b from ⟨hd.basis, hd.basis⟩).injective
  have hne : tag (b t) ≠ tag (b i) :=
    fun he => (ne_of_lt hj) (congrArg Fin.val (hb (hs.injective he)))
  change (!(d.basis[t.val]! == tag (b i))) = true
  simp [hs.slots, hne]

theorem Stored.not_slot (hs : Stored d tag ordinary b A) (k : Fin n)
    (hf : ∀ j, b j ≠ ordinary k) : d.slot? k.val = none := by
  unfold Reference.Dictionary.slot?
  rw [List.find?_range_eq_none]
  intro j hj
  let t : Fin r := ⟨j, by rwa [hs.rows] at hj⟩
  have hn : tag (b t) ≠ k.val := fun he => hf t (hs.injective (he.trans (hs.ids k).symm))
  change (!(d.basis[t.val]! == k.val)) = true
  simp [hs.slots, hn]

/-- A true nonbasic exchange succeeds in the *executable* reference.
Both the stored slots and every permanent column realize the new basis.
This theorem makes no assumption that the execution returned success. -/
theorem Stored.pivot [CharP K 2] (hs : Stored d tag ordinary b A)
    (hd : Dictionary D b A) (i : Fin r) (e : Fin n)
    (hf : ∀ j, b j ≠ ordinary e) (ha : A i (ordinary e) ≠ 0) :
    ∃ d', d.pivot (tag (b i)) e.val = some d' ∧
      Stored d' tag ordinary (Function.update b i (ordinary e)) (GX.pivot A i (ordinary e)) ∧
      Dictionary D (Function.update b i (ordinary e)) (GX.pivot A i (ordinary e)) := by
  have he : e.val < d.col.size := by rw [hs.width]; exact e.isLt
  have hi : i.val < d.basis.size := by rw [hs.rows]; exact i.isLt
  have hp : d.entry i.val e.val = true := by
    by_contra hn
    apply ha
    rw [hs.table]
    simp [digit, hn]
  have hone : A i (ordinary e) = 1 := by rw [hs.table, hp]; rfl
  let u := d.col[e.val]! ^^^ (1 <<< i.val)
  let f : ℕ → ℕ := fun z => if z.testBit i.val then z ^^^ u else z
  let d' : Reference.Dictionary := ⟨d.basis.set! i.val e.val, d.col.map f⟩
  refine ⟨d', ?_, ?_, hd.exchange ha⟩
  · simp [Reference.Dictionary.pivot, hs.slot hd i, hs.not_slot e hf, hp, he,
      Nat.not_le_of_lt he, d', u, f]
  · refine ⟨hs.injective, hs.ids, (Array.size_set! _ _ _).trans hs.rows,
      Array.size_map.trans hs.width, ?_, ?_⟩
    · intro j
      change (d.basis.set! i.val e.val)[j.val]! = _
      by_cases h : j = i
      · subst j
        rw [Array.getElem!_set!_self _ _ _ hi, Function.update_self, hs.ids]
      · rw [Array.getElem!_set!_ne _ _ _ _ (fun heq => h (Fin.ext heq.symm)),
          Function.update_of_ne h, hs.slots]
    · intro j k
      have hk : k.val < d.col.size := by rw [hs.width]; exact k.isLt
      have hk' : k.val < (d.col.map f).size := by rw [Array.size_map]; exact hk
      simp only [GX.pivot, Matrix.of_apply, hone, div_one, hs.table, Reference.Dictionary.entry,
        show d'.col = d.col.map f from rfl, Array.getElem?_eq_getElem hk',
        Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem he, Option.getD_some,
        Array.getElem_map]
      unfold f u
      simp only [getElem!_pos d.col e.val he]
      exact (bit_pivot d.col[k.val] d.col[e.val] i j).symm

end WMI.GX

