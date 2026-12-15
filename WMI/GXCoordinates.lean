import WMI.GXBankRestart
import WMI.Adjust

/-!
# Logical key order and physical packet order

The same read-only index is used before and after the threshold loop.
Each endpoint has an address, a bit position, and two singleton-role
bits derived from the two basis maps. There are no numerical labels,
terminal minimum or comparison outcomes in this table.
-/
namespace WMI.GX.Net.Physical.Book.Link
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} [Field K] {r b n p : ℕ} {g : Book E K r b}
variable {s t : State b} {u v : V E r} {vs : List (V E r)}
variable [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At}

def Starts (q : c.At) (v : V E r) := ∃ i k, q.b₀ i = .inr k ∧ v = (false,.inr k)
def Ends (q : c.At) (v : V E r) := ∃ i k, q.b₁ i = .inr k ∧ v = (true,.inr k)

instance startDec (q : c.At) (v : V E r) : Decidable (Starts q v) := by
  unfold Starts;infer_instance
instance endDec (q : c.At) (v : V E r) : Decidable (Ends q v) := by
  unfold Ends;infer_instance

theorem seed (q : c.At) (v : V E r) :
    Net.initial q v = if Starts q v then 0 else 5*r+1 := by
  rcases v with ⟨a,e|k⟩
  · cases a <;> simp [Starts,Net.initial]
  · cases a <;> simp [Starts,Net.initial]

structure Slot (g : Book E K r b) (q : c.At) (s : State b)
    (p : ℕ) (v : V E r) : Prop where
  address : (s.mem (word b p)).val = g.directory.addr v
  index : (s.mem (word b (p+1))).val = (g.directory.lane v).val
  beginBit : s.mem (word b (p+2)) = word b (if Starts q v then 1 else 0)
  endBit : s.mem (word b (p+3)) = word b (if Ends q v then 1 else 0)

def Slots (g : Book E K r b) (q : c.At) (s : State b) (p : ℕ) (vs : List (V E r)) :=
  ∀ j v, vs[j]? = some v → Slot g q s (p+4*j) v

theorem Slots.head (h : Slots g q s p (v::vs)) : Slot g q s p v := by
  simpa using h 0 v rfl

theorem Slots.tail (h : Slots g q s p (v::vs)) : Slots g q s (p+4) vs := by
  intro j u he
  rw [show p+4+4*j = p+4*(j+1) by omega]
  exact h (j+1) u he

theorem Slots.keep (h : Slots g q s p vs) (fit : p+4*vs.length < 2^b)
    (fr : ∀ x : Word b, p ≤ x.val → x.val < p+4*vs.length → t.mem x = s.mem x) :
    Slots g q t p vs := by
  intro j v hv
  have hj : j < vs.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hv
    contradiction
  have use {a} (hl : p+4*j ≤ a) (hu : a < p+4*j+4) : t.mem (word b a) = s.mem (word b a) :=
    fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)
  have hs := h j v hv
  refine ⟨?_,?_,?_,?_⟩ <;> rw [use (by omega) (by omega)]
  · exact hs.address
  · exact hs.index
  · exact hs.beginBit
  · exact hs.endBit

theorem Slots.agree (h : Slots g q s p vs) (eq : t.mem = s.mem) : Slots g q t p vs := by
  intro j v hv
  have l := h j v hv
  refine ⟨?_,?_,?_,?_⟩ <;> rw [eq]
  · exact l.address
  · exact l.index
  · exact l.beginBit
  · exact l.endBit

omit [Field K] in
theorem distance_low (g : Book E K r b) (v : V E r) :
    g.space.base ≤ g.directory.addr v :=
  (Nat.le_add_right _ _).trans (g.space.inside _ (g.valid v)).1

omit [Field K] in
theorem pass {d : V E r → ℕ} (hi : Mate.Image g.directory s d)
    (fr : ∀ x : Word b, g.space.base ≤ x.val → t.mem x = s.mem x) :
    Mate.Image g.directory t d := by
  intro v
  have h := hi v
  have fit := g.directory.fits v
  have hl := distance_low g v
  refine ⟨h.1,?_⟩
  intro j hj
  rw [fr _ (by rw [word_exact (by omega)];omega)]
  exact h.2 j hj

omit [Field K] in
theorem protect {d : ℕ} (pts : Index.Points s t (g.directory.addr v) (planes r)
    (g.directory.lane v) d)
    (fr : Frame s t (g.directory.addr v) (planes r)) (ne : u ≠ v) {x : ℕ}
    (h : Bits.Lane s (g.directory.addr u) (planes r) (g.directory.lane u) x) :
    Bits.Lane t (g.directory.addr u) (planes r) (g.directory.lane u) x := by
  rcases g.directory.apart u v ne with ⟨eq,neq⟩|out
  · rw [eq] at h ⊢
    exact pts.keep neq h
  · have hs := g.directory.fits u
    refine ⟨h.1,?_⟩
    intro j hj
    rw [fr.mem _ (by rw [word_exact (by omega)];omega)]
    exact h.2 j hj

end WMI.GX.Net.Physical.Book.Link
