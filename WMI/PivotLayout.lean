import WMI.PivotAppend

/-!
# Flat regions for live cache memory

All times except the completion of a whole pivot, the old active image remains
valid. Writes at the next correction index cannot alter it, even when they
reuse stale cells from a previous flush. The coordinates of the new factor
become active simultaneously by changing the count. There is no hidden
allocation or assumption that unused cells are zero.
-/
namespace WMI.PivotCache.Layout

open WMI.RAM WMI.PivotCache.Word

structure Region where
  cap : Nat
  a : Nat
  u : Nat
  v : Nat
  add : Nat
  mul : Nat
  sub : Nat
  inv : Nat
  deriving Repr

def Region.base (L : Region) {r n : Nat} (i : Fin r) (j : Fin n) := L.a+i.val*n+j.val
def Region.left (L : Region) {r : Nat} (i : Fin r) (t : Nat) := L.u+i.val*L.cap+t
def Region.right (L : Region) {n : Nat} (j : Fin n) (t : Nat) := L.v+j.val*L.cap+t

structure Bounds (L : Region) (b q r n : Nat) : Prop where
  one : 1 < 2^b
  rows : r ≤ 2^b
  cols : n ≤ 2^b
  card : q ≤ 2^b
  capacity : L.cap ≤ 2^b
  ab : L.a + r*n ≤ L.u
  bc : L.u + r*L.cap ≤ L.v
  ca : L.v + n*L.cap ≤ L.add
  am : L.add + q*q ≤ L.mul
  ms : L.mul + q*q ≤ L.sub
  si : L.sub + q*q ≤ L.inv
  end_ : L.inv + q ≤ 2^b

variable {F : Type} [Field F] {b q r n : Nat} {e : F ≃ Fin q}
  {L : Region} {s t : State b} {C : Cache F r n}

private theorem base_bounds (h : Bounds L b q r n) (i : Fin r) (j : Fin n) :
    L.a ≤ L.base i j ∧ L.base i j < L.u := by
  have := Address.digit_lt i.isLt j.isLt
  unfold Address.digit at this
  have := h.ab
  unfold Region.base
  omega

private theorem u_bounds (h : Bounds L b q r n) (i : Fin r) {k : Nat} (hk : k < L.cap) :
    L.u ≤ L.left i k ∧ L.left i k < L.v := by
  have := Address.digit_lt i.isLt hk
  unfold Address.digit at this
  have := h.bc
  unfold Region.left
  omega

private theorem v_bounds (h : Bounds L b q r n) (j : Fin n) {k : Nat} (hk : k < L.cap) :
    L.v ≤ L.right j k ∧ L.right j k < L.add := by
  have := Address.digit_lt j.isLt hk
  unfold Address.digit at this
  have := h.ca
  unfold Region.right
  omega

theorem Bounds.chain (h : Bounds L b q r n) :
    L.a ≤ L.u ∧ L.u ≤ L.v ∧ L.v ≤ L.add ∧ L.add ≤ L.mul ∧ L.mul ≤ L.sub ∧
      L.sub ≤ L.inv ∧ L.inv ≤ 2^b := by
  have := h.ab; have := h.bc; have := h.ca
  have := h.am; have := h.ms; have := h.si; have := h.end_
  omega

theorem addr_diff {x y : Nat} (hx : x < 2^b) (hy : y < 2^b) (hn : x ≠ y) :
    word b x ≠ word b y := by
  intro e
  apply hn
  simpa only [word_exact hx, word_exact hy] using congrArg Fin.val e

/-- Every live table, cache base and factor entry is current. No time/size
claim about decoding abstraction is made; it is used only for refinement. -/
structure Image (e : F ≃ Fin q) (s : State b) (L : Region) (C : Cache F r n) : Prop where
  bound : Bounds L b q r n
  room : C.history.length ≤ L.cap
  mul : Table e (·*·) s L.mul
  add : Table e (·+·) s L.add
  sub : Table e (·-·) s L.sub
  inverse : Append.Inverses e s L.inv
  base : ∀ i j, s.mem (word b (L.base i j)) = enc e b (C.base i j)
  left : ∀ i (t : Fin C.history.length), s.mem (word b (L.left i t.val)) = enc e b (C.left i t)
  right : ∀ j (t : Fin C.history.length), s.mem (word b (L.right j t.val)) = enc e b (C.right t j)

theorem Image.congr (h : Image e s L C) (eq : s.mem = t.mem) : Image e t L C := by
  refine ⟨h.bound, h.room, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | intro x y; rw [← eq]; exact h.mul x y
    | intro x y; rw [← eq]; exact h.add x y
    | intro x y; rw [← eq]; exact h.sub x y
    | intro x; rw [← eq]; exact h.inverse x
    | intro i j; rw [← eq]; exact h.base i j
    | intro i j; rw [← eq]; exact h.left i j
    | intro i j; rw [← eq]; exact h.right i j

omit [Field F] in
private theorem cells {xs : List F} {p : Nat}
    (h : ∀ (i : Fin xs.length), s.mem (word b (p+i.val)) = enc e b xs[i]) :
    Cells e s p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons f fs ih =>
    constructor
    · exact h ⟨0, by simp⟩
    · apply ih
      intro t
      rw [show p+1+t.val = p+(t.val+1) by omega]
      exact h t.succ

theorem Image.site (h : Image e s L C) {i : Fin r} {j : Fin n}
    (g : Registers (q := q) s C L.cap L.u L.v L.a L.add L.mul i j) :
    Append.Site e s C L.cap L.u L.v L.a L.add L.mul i j := by
  refine ⟨g,h.add,h.mul,cells ?_,cells ?_,h.base i j⟩
  · intro k
    have k' : k.val < C.history.length := by simpa only [List.length_map] using k.isLt
    change s.mem (word b (L.u+i.val*L.cap+k.val)) = enc e b ((C.history.map fun o => o.u i)[k.val])
    rw [List.getElem_map]
    exact h.left i ⟨k.val,k'⟩
  · intro k
    have k' : k.val < C.history.length := by simpa only [List.length_map] using k.isLt
    change s.mem (word b (L.v+j.val*L.cap+k.val)) = enc e b ((C.history.map fun o => o.v j)[k.val])
    rw [List.getElem_map]
    exact h.right j ⟨k.val,k'⟩

/-- The frame condition only specifies writes to the *next* U/V cells.
Some, all or none can have been written. -/
def Fresh (s t : State b) (L : Region) (r n k : Nat) : Prop :=
  ∀ z, (∀ i : Fin r, z ≠ word b (L.left i k)) →
    (∀ j : Fin n, z ≠ word b (L.right j k)) → t.mem z = s.mem z

theorem Fresh.refl (s : State b) (L : Region) (r n k : Nat) : Fresh s s L r n k :=
  fun _ _ _ => rfl

theorem Fresh.trans {u : State b} {k : Nat} (h : Fresh s t L r n k)
    (g : Fresh t u L r n k) : Fresh s u L r n k :=
  fun z hl hr => (g z hl hr).trans (h z hl hr)

theorem write_left (i : Fin r) (x : Word b) (k : Nat) :
    Fresh s (s.write (word b (L.left i k)) x) L r n k :=
  fun _ h _ => State.write_ne _ _ (h i)

theorem write_right (j : Fin n) (x : Word b) (k : Nat) :
    Fresh s (s.write (word b (L.right j k)) x) L r n k :=
  fun _ _ h => State.write_ne _ _ (h j)

theorem left_neq (h : Bounds L b q r n) {i j : Fin r} {a c : Nat}
    (ha : a < L.cap) (hc : c < L.cap) (hneq : i ≠ j ∨ a ≠ c) :
    word b (L.left i a) ≠ word b (L.left j c) := by
  have h₁ := (u_bounds h i ha).2
  have h₂ := (u_bounds h j hc).2
  obtain ⟨_,_,_,_,_,_,_⟩ := h.chain
  apply addr_diff (by omega) (by omega)
  intro he
  have he' : Address.digit L.cap i.val a = Address.digit L.cap j.val c := by
    unfold Region.left at he
    unfold Address.digit
    omega
  rcases Address.digit_inj ha hc he' with ⟨hl,hr⟩
  exact hneq.elim (fun h => h (Fin.ext hl)) (fun h => h hr)

theorem right_neq (h : Bounds L b q r n) {i j : Fin n} {a c : Nat}
    (ha : a < L.cap) (hc : c < L.cap) (hneq : i ≠ j ∨ a ≠ c) :
    word b (L.right i a) ≠ word b (L.right j c) := by
  have h₁ := (v_bounds h i ha).2
  have h₂ := (v_bounds h j hc).2
  obtain ⟨_,_,_,_,_,_,_⟩ := h.chain
  apply addr_diff (by omega) (by omega)
  intro he
  have he' : Address.digit L.cap i.val a = Address.digit L.cap j.val c := by
    unfold Region.right at he
    unfold Address.digit
    omega
  rcases Address.digit_inj ha hc he' with ⟨hl,hr⟩
  exact hneq.elim (fun h => h (Fin.ext hl)) (fun h => h hr)

theorem cross_neq (h : Bounds L b q r n) (i : Fin r) (j : Fin n) {a c : Nat}
    (ha : a < L.cap) (hc : c < L.cap) :
    word b (L.left i a) ≠ word b (L.right j c) := by
  have h₁ := (u_bounds h i ha).2
  obtain ⟨h₂,h₃⟩ := v_bounds h j hc
  obtain ⟨_,_,_,_,_,_,_⟩ := h.chain
  exact addr_diff (by omega) (by omega) (by omega)

private theorem rom_frame (h : Image e s L C) (hf : Fresh s t L r n C.history.length)
    (hr : C.history.length < L.cap) {x : Nat} (hlo : L.add ≤ x) (hhi : x < 2^b) :
    t.mem (word b x) = s.mem (word b x) := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h.bound.chain
  exact hf _ (fun i => have := (u_bounds h.bound i hr).2; addr_diff hhi (by omega) (by omega))
    (fun j => have := (v_bounds h.bound j hr).2; addr_diff hhi (by omega) (by omega))

theorem Image.fresh (h : Image e s L C) (hf : Fresh s t L r n C.history.length)
    (hr : C.history.length < L.cap) : Image e t L C := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h.bound.chain
  have slots {x y : F} : Address.digit q (e x).val (e y).val < q*q :=
    Address.digit_lt (e x).isLt (e y).isLt
  refine ⟨h.bound,h.room,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    have hg := slots (x := x) (y := y)
    have := h.bound.ms
    unfold Address.digit at hg
    rw [Nat.mul_comm (e x).val q] at hg
    rw [rom_frame h hf hr (by unfold address; omega) (by unfold address; omega)]
    exact h.mul x y
  · intro x y
    have hg := slots (x := x) (y := y)
    have := h.bound.am
    unfold Address.digit at hg
    rw [Nat.mul_comm (e x).val q] at hg
    rw [rom_frame h hf hr (by unfold address; omega) (by unfold address; omega)]
    exact h.add x y
  · intro x y
    have hg := slots (x := x) (y := y)
    have := h.bound.si
    unfold Address.digit at hg
    rw [Nat.mul_comm (e x).val q] at hg
    rw [rom_frame h hf hr (by unfold address; omega) (by unfold address; omega)]
    exact h.sub x y
  · intro x
    have := h.bound.end_
    have := (e x).isLt
    rw [rom_frame h hf hr (by omega) (by omega)]
    exact h.inverse x
  · intro i j
    have hb := (base_bounds h.bound i j).2
    rw [hf]
    · exact h.base i j
    · intro k
      obtain ⟨hl, hh⟩ := u_bounds h.bound k hr
      exact addr_diff (by omega) (by omega) (by omega)
    · intro f
      obtain ⟨hl, hh⟩ := v_bounds h.bound f hr
      exact addr_diff (by omega) (by omega) (by omega)
  · intro i k
    have hk := k.isLt
    rw [hf _ (fun y => left_neq h.bound (by omega) hr (Or.inr (by omega)))
      (fun f => cross_neq h.bound i f (by omega) hr)]
    exact h.left i k
  · intro j k
    have hk := k.isLt
    rw [hf _ (fun y => (cross_neq h.bound y j hr (by omega)).symm)
      (fun z => right_neq h.bound (by omega) hr (Or.inr (by omega)))]
    exact h.right j k

theorem Image.commit (h : Image e s L C) (hr : C.history.length < L.cap)
    (o : Outer F r n)
    (hu : ∀ i, s.mem (word b (L.left i C.history.length)) = enc e b (o.u i))
    (hv : ∀ j, s.mem (word b (L.right j C.history.length)) = enc e b (o.v j)) :
    Image e s L (C.push o) := by
  refine ⟨h.bound, ?_, h.mul, h.add, h.sub, h.inverse, h.base, ?_, ?_⟩
  · simpa [Cache.push] using hr
  · intro i k
    have hk' : k.val < C.history.length+1 := by simpa [Cache.push] using k.isLt
    by_cases hk : k.val < C.history.length
    · refine (h.left i ⟨k.val,hk⟩).trans (congrArg (enc e b) ?_)
      change C.history[k.val].u i = (C.history++[o])[k.val].u i
      rw [List.getElem_append_left hk]
    · have he : k.val = C.history.length := by omega
      have hs : ((C.push o).left i k) = o.u i := by
        change (C.history++[o])[k.val].u i = o.u i
        rw [List.getElem_append_right (by omega : C.history.length ≤ k.val)]
        have hx : k.val - C.history.length = 0 := by omega
        simp only [hx, List.getElem_cons_zero]
      simpa only [he, hs] using hu i
  · intro j k
    have hk' : k.val < C.history.length+1 := by simpa [Cache.push] using k.isLt
    by_cases hk : k.val < C.history.length
    · refine (h.right j ⟨k.val,hk⟩).trans (congrArg (enc e b) ?_)
      change C.history[k.val].v j = (C.history++[o])[k.val].v j
      rw [List.getElem_append_left hk]
    · have he : k.val = C.history.length := by omega
      have hs : ((C.push o).right k j) = o.v j := by
        change (C.history++[o])[k.val].v j = o.v j
        rw [List.getElem_append_right (by omega : C.history.length ≤ k.val)]
        have hx : k.val - C.history.length = 0 := by omega
        simp only [hx, List.getElem_cons_zero]
      simpa only [he, hs] using hv j

end WMI.PivotCache.Layout
