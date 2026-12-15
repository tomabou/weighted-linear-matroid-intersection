import WMI.GXFrontLoop
import WMI.GXRowImage

/-!
# Activation is exactly the semantic Dijkstra wave

The array may include an incomplete final packet. The tail distance
planes are completely unconstrained; only the open bits must be zero
there. A single test of register 107 distinguishes an empty wave.
-/
namespace WMI.GX.Bits.Front
open WMI.RAM WMI.GX.Dist WMI.GX.Net.Lane

variable {b p q w a k : ℕ} {s t : State b} {i : Fin b}
variable {V : Type} [DecidableEq V] {vs : List V} {m : Wave.Mark V}

theorem any_lane (s : State b) (p w : ℕ) (i : Fin b) : ∃ x, Bits.Lane s p w i x := by
  induction w generalizing p with
  | zero => exact ⟨0,by simp [Bits.Lane]⟩
  | succ w ih =>
    obtain ⟨x,hx⟩ := ih (p+1)
    exact ⟨_,consLane hx rfl⟩

theorem detect (x : Word b) : x ≠ word b 0 ↔ ∃ i : Fin b, bit x i = true := by
  constructor
  · intro h
    by_contra! hz
    apply h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < b
    · have := hz ⟨j,hj⟩
      simpa [bit] using this
    · have lt : x.val < 2^j := x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow lt]
  · rintro ⟨i,h⟩ rfl
    simp [bit] at h

def slot (vs : List V) (j : ℕ) (i : Fin b) := vs[j*b+i.val]?

structure Input (s : State b) (vs : List V) (m : Wave.Mark V) (p q a w k : ℕ) : Prop where
  alive : ∀ j < k, ∀ i : Fin b, bit (s.mem (word b (a+2*j))) i = true ↔
    ∃ v, slot vs j i = some v ∧ v ∉ m.closed
  data : ∀ j < k, ∀ (i : Fin b) v, slot vs j i = some v →
    Bits.Lane s (p+j*w) w i (m.label v)
  time : ∀ i : Fin b, Bits.Lane s q w i m.time

structure Output (t : State b) (vs : List V) (m : Wave.Mark V) (a k : ℕ) : Prop where
  front : ∀ j < k, ∀ i : Fin b, bit (t.mem (word b (a+2*j+1))) i = true ↔
    ∃ v, slot vs j i = some v ∧ Wave.Ready m v
  pending : ∀ j < k, ∀ i : Fin b, bit (t.mem (word b (a+2*j))) i = true ↔
    ∃ v, slot vs j i = some v ∧ v ∉ m.closed ∪ (Wave.front vs m).toFinset

omit [DecidableEq V] in
theorem slot_mem {j : ℕ} {v : V} (hv : slot vs j i = some v) : v ∈ vs :=
  List.mem_of_getElem? hv

theorem Input.update (input : Input s vs m p q a w k)
    (marks : ∀ j < k, Marked s t (p+j*w) q (a+2*j) w) : Output t vs m a k := by
  constructor
  · intro j hj i
    cases he : slot vs j i with
    | none =>
      obtain ⟨x,hx⟩ := any_lane s (p+j*w) w i
      rw [(marks j hj).front _ _ _ hx (input.time i),input.alive _ hj]
      simp [he]
    | some v =>
      rw [(marks j hj).front _ _ _ (input.data j hj i v he) (input.time i),input.alive _ hj]
      simp [he,Wave.Ready]
  · intro j hj i
    cases he : slot vs j i with
    | none =>
      obtain ⟨x,hx⟩ := any_lane s (p+j*w) w i
      rw [(marks j hj).pending _ _ _ hx (input.time i),input.alive _ hj]
      simp [he]
    | some v =>
      rw [(marks j hj).pending _ _ _ (input.data j hj i v he) (input.time i),input.alive _ hj]
      have hv := slot_mem he
      simp [he,Wave.front,hv,Wave.Ready]
      intro hl
      simp [hl]

theorem Output.hit (out : Output t vs m a (packets vs.length b)) (hb : 0 < b)
    (flag : ∀ i, bit (t.reg 107) i = true ↔ FrontBit t a (packets vs.length b) i) :
    t.reg 107 ≠ word b 0 ↔ Wave.front vs m ≠ [] := by
  rw [detect,List.ne_nil_iff_exists_cons]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨j,hj,hx⟩ := (flag i).mp h
    obtain ⟨v,hv,hr⟩ := (out.front j hj i).mp hx
    have hm : v ∈ Wave.front vs m := List.mem_filter.mpr ⟨slot_mem hv,decide_eq_true hr⟩
    cases h : Wave.front vs m with
    | nil => simp [h] at hm
    | cons x xs => exact ⟨x,xs,rfl⟩
  · rintro ⟨v,tail,h⟩
    have hv : v ∈ Wave.front vs m := by simp [h]
    obtain ⟨hm,hr⟩ := List.mem_filter.mp hv
    obtain ⟨j,hj,hv⟩ := List.getElem_of_mem hm
    refine ⟨Stream.lane hb j,(flag _).mpr ⟨j/b,Stream.packet hb hj,
      (out.front _ (Stream.packet hb hj) _).mpr ⟨v,?_,of_decide_eq_true hr⟩⟩⟩
    unfold slot Stream.lane
    dsimp only
    rw [Nat.div_add_mod' j b,List.getElem?_eq_getElem hj,hv]

theorem dispatch (h : Args s p q a w (packets vs.length b)) (hb : 0 < b)
    (input : Input s vs m p q a w (packets vs.length b)) :
    ∃ t, Exec scan s (cost w (packets vs.length b)) t ∧
      Outside s t a (packets vs.length b) ∧ Output t vs m a (packets vs.length b) ∧
      (t.reg 107 ≠ word b 0 ↔ Wave.front vs m ≠ []) := by
  obtain ⟨t,e,fr,marks,flag⟩ := execute_scan h
  have output := input.update marks
  exact ⟨t,e,fr,output,output.hit hb flag⟩

end WMI.GX.Bits.Front
