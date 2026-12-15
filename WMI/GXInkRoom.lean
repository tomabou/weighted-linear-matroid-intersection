import WMI.GXInkWrite

/-!
# Two disjoint, strided packet vectors

Earlier scatter results survive both same-word and cross-word writes.
The frame refers only to the two reserved intervals, not to all the
memory between them.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Ink
open WMI.RAM Lane Lane.Stream Atlas

variable {b p m w n i j x y : ℕ} {s t u : State b} {on bit : Bool}

def size (b n w : ℕ) := packets n b * w

structure Room (b p m n w : ℕ) : Prop where
  big : 1 < b
  wide : w ≤ b
  pos : 0 < w
  split : p+size b n w < m
  high : m+size b n w < 2^b

def Away (s t : State b) (p m n w : ℕ) :=
  ∀ z, (z.val < p ∨ p+size b n w ≤ z.val) →
    (z.val < m ∨ m+size b n w ≤ z.val) → t.mem z = s.mem z

theorem Away.trans (h : Away s t p m n w) (k : Away t u p m n w) :
    Away s u p m n w := fun i hi hj => (k i hi hj).trans (h i hi hj)

theorem Away.low (h : Away s t p m n w) (room : Room b p m n w)
    (z : Word b) (hz : z.val < p) : t.mem z = s.mem z :=
  h z (.inl hz) (.inl (by have := room.split;omega))

namespace Room
variable (h : Room b p m n w)

theorem positive (h : Room b p m n w) : 0 < b := Nat.zero_lt_of_lt h.big
theorem limit (h : Room b p m n w) (hi : i<n) (base : ℕ) :
    base ≤ loc base w b i ∧ loc base w b i+w ≤ base+size b n w := by
  have h₁ := Nat.mul_le_mul_right w (packet h.positive hi)
  rw [Nat.succ_mul] at h₁
  unfold loc size;omega

theorem fits (h : Room b p m n w) (hi : i<n) :
    loc p w b i < loc m w b i ∧ loc m w b i + w < 2^b := by
  have := h.split
  exact ⟨by unfold loc;omega,(h.limit hi m).2.trans_lt h.high⟩

def Live (h : Room b p m n w) (s : State b) (i x : ℕ) (on : Bool) :=
  Placed s (loc p w b i) (loc m w b i) w (lane h.positive i) x on

def Step (h : Room b p m n w) (s t : State b) (i x : ℕ) (on : Bool) :=
  Changed s t (loc p w b i) (loc m w b i) w (lane h.positive i) x on

variable {h : Room b p m n w}
theorem Step.hit (run : h.Step s t i x on) (small : x < 2^w) : h.Live t i x on :=
  Changed.put run small

theorem Step.away (run : h.Step s t i x on) (hi : i<n) : Away s t p m n w := by
  intro z hz hh
  have := h.limit hi p
  have := h.limit hi m
  have := h.pos
  exact Changed.frame run z (by omega) (by omega)

theorem Step.keep (run : h.Step s t i x on)
    (hi : i<n) (hj : j<n) (ne : j ≠ i) (live : h.Live s j y bit) : h.Live t j y bit := by
  obtain ⟨lp,up⟩ := h.limit hi p
  obtain ⟨lm,um⟩ := h.limit hi m
  obtain ⟨lp',up'⟩ := h.limit hj p
  obtain ⟨lm',um'⟩ := h.limit hj m
  have hv := h.high
  have hp := h.pos
  have hd := h.split
  by_cases eq : j/b = i/b
  · have different : lane h.positive j ≠ lane h.positive i := by
      intro e
      have em : j%b = i%b := congrArg Fin.val e
      have hx := Nat.div_add_mod j b
      rw [eq,em,Nat.div_add_mod] at hx
      exact ne hx.symm
    unfold Live loc at live ⊢
    rw [eq] at live ⊢
    exact Changed.same run different live
  · have sep (v : ℕ) : loc v w b j+w ≤ loc v w b i ∨ loc v w b i+w ≤ loc v w b j := by
      rcases lt_or_gt_of_ne eq with e|e
      · have := Nat.mul_le_mul_right w e
        rw [Nat.succ_mul] at this
        unfold loc;omega
      · have := Nat.mul_le_mul_right w e
        rw [Nat.succ_mul] at this
        unfold loc;omega
    have := sep p
    have := sep m
    refine ⟨⟨live.1.1,?_⟩,?_⟩
    · intro k hk
      rw [Changed.frame run _
        (by rw [word_exact (by omega : loc m w b j+k < 2^b)];omega)
        (by rw [word_exact (by omega : loc m w b j+k < 2^b)];omega)]
      exact live.1.2 k hk
    · rw [Changed.frame run _
        (by rw [word_exact (by omega : loc p w b j < 2^b)];omega)
        (by rw [word_exact (by omega : loc p w b j < 2^b)];omega)]
      exact live.2

end Room
end WMI.GX.Net.Physical.Book.Link.Build.Ink
