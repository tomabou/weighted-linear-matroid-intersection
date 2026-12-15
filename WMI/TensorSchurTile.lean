import WMI.TensorSchurGather
import WMI.TensorTailRows
import WMI.PackedDispatch

/-! The selected packed group is an actual callable-multiplier right operand.
Only the last packet needs canonical encoded zeros beyond valid lanes. -/
namespace WMI.TensorPrune.SchurTile
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.ProfileDriver
variable {F : Type} [Field F] {b q n m : ℕ} {s t : State b}

variable {g : Layout}

def rhs (M : Matrix (Fin n) (Fin g.columns) F) (sel : Fin m → Fin n)
    (start k : ℕ) (l : Fin b) : Matrix (Fin m) (Fin k) F :=
  Matrix.of fun i j =>
    if h : (start+j.val)*g.lanes+l.val<g.columns then
      M (sel i) ⟨(start+j.val)*g.lanes+l.val,h⟩
    else 0

omit [Field F] in
theorem read_live (e : F ≃ Fin q) {g : Layout} {M : Matrix (Fin n) (Fin g.columns) F}
    (sel : Fin m → Fin n) {src dst start width : ℕ} (A : PackedMat e s g src M)
    (R : start+width≤g.packets)
    (V : ∀ (i : Fin m) (j : Fin width) z, z<q →
      t.mem (word b (dst+i.val*(width*q)+j.val*q+z))=
        s.mem (word b (src+(sel i).val*rowWords g q+(start+j.val)*q+z)))
    (i : Fin m) (j : Fin width) (l : Fin b) (hL : l.val<g.lanes)
    (hN : (start+j.val)*g.lanes+l.val<g.columns) :
    Enc (Image.codec e) t (word b (dst+i.val*(width*q)+j.val*q)) l
      (M (sel i) ⟨_,hN⟩) := by
  have hJ : start+j.val<g.packets := by have := j.isLt;omega
  intro x
  unfold hit
  rw [show slot (Image.codec e) (word b (dst+i.val*(width*q)+j.val*q)) x =
    word b (dst+i.val*(width*q)+j.val*q+(e x).val) from wAdd _ _,V i j _ (e x).isLt]
  have h := A (sel i) (start+j.val) hJ l hL hN x
  unfold hit at h
  rwa [show slot (Image.codec e) (word b (src+(sel i).val*rowWords g q+(start+j.val)*q)) x =
    word b (src+(sel i).val*rowWords g q+(start+j.val)*q+(e x).val) from wAdd _ _] at h

structure Cut (g : Layout) (start width valid L : ℕ) : Prop where
  positive : 0<width
  lanes : L=g.lanes
  within : start+width≤g.packets
  bounded : valid≤L
  live : ∀ j<width, ∀ l<L, (start+j)*L+l<g.columns ↔ j+1<width ∨ l<valid

theorem clean (e : F ≃ Fin q) {g : Layout} {M : Matrix (Fin n) (Fin g.columns) F}
    (sel : Fin m → Fin n) {src dst start width valid L : ℕ}
    (A : PackedMat e s g src M) (C : Cut g start width valid L)
    (V : ∀ (i : Fin m) (j : Fin width) z, z<q →
      t.mem (word b (dst+i.val*(width*q)+j.val*q+z))=
        s.mem (word b (src+(sel i).val*rowWords g q+(start+j.val)*q+z)))
    (T : TailRows.Args t (dst+(width-1)*q) valid L (width*q) m)
    (hL : L≤b) (hL₀ : 0<L) (hq : q≤width*q)
    (hr : m<2^b) (hf : dst+(width-1)*q+m*(width*q)≤2^b) :
    ∃ u, Exec (TailRows.scan e) t (TailRows.ticks q m) u ∧
      Load.Outside t u dst (m*(width*q)) ∧
      ∀ l : Fin b, l.val<L → Call.RowsAt e u l dst (width*q) (rhs M sel start width l) := by
  obtain ⟨u,he,hF,_,hLive,hZero⟩ := TailRows.execute e T C.bounded hL hL₀ hq hf hr
  have packetEnd : (width-1)*q+q=width*q := by
    rw [←Nat.succ_mul]
    congr
    have := C.positive
    omega
  refine ⟨u,he,?_,?_⟩
  · intro a ha
    apply hF
    intro i hi
    have hm := Nat.mul_le_mul_right (width*q) (show i+1≤m by omega)
    rw [Nat.succ_mul] at hm
    omega
  · intro l hl i j
    have hL' : l.val<g.lanes := C.lanes ▸ hl
    have hj := j.isLt
    have hi := i.isLt
    have h := (C.live j.val hj l.val hl)
    rw [C.lanes] at h
    by_cases hj' : j.val+1<width
    · have hN := h.mpr (.inl hj')
      have P := read_live e sel A C.within V i j l hL' hN
      have hjq := Nat.mul_le_mul_right q (show j.val+1≤width-1 by omega)
      rw [Nat.succ_mul] at hjq
      have hf' : dst+i.val*(width*q)+j.val*q+q≤2^b := by
        have hm := Nat.mul_le_mul_right (width*q) (show i.val+1≤m from hi)
        rw [Nat.succ_mul] at hm
        omega
      intro x
      unfold hit
      have hx := (e x).isLt
      rw [show rhs M sel start width l i j = M (sel i) ⟨_,hN⟩ by simp [rhs,hN]]
      rw [show slot (Image.codec e) (word b (dst+i.val*(width*q)+j.val*q)) x =
        word b (dst+i.val*(width*q)+j.val*q+(e x).val) from wAdd _ _,
        hF _ (by
          intro r hr'
          rw [word_exact (by omega)]
          by_cases hx' : i.val≤r
          · have hm := Nat.mul_le_mul_right (width*q) hx'
            omega
          · have hm := Nat.mul_le_mul_right (width*q) (show r+1 ≤ i.val by omega)
            rw [Nat.succ_mul] at hm
            omega)]
      have Hp := P x
      unfold hit at Hp
      rwa [show slot (Image.codec e) (word b (dst+i.val*(width*q)+j.val*q)) x =
        word b (dst+i.val*(width*q)+j.val*q+(e x).val) from wAdd _ _] at Hp
    · have final : j.val=width-1 := by omega
      have loc : dst+i.val*(width*q)+j.val*q=dst+(width-1)*q+i.val*(width*q) := by rw [final]; ac_rfl
      rw [loc]
      by_cases no : l.val<valid
      · have hn := h.mpr (.inr no)
        rw [show rhs M sel start width l i j = M (sel i) ⟨_,hn⟩ by simp [rhs,hn]]
        apply hLive _ hi _ no _
        rw [←loc]
        exact read_live e sel A C.within V i j l hL' hn
      · have hn : ¬(start+j.val)*g.lanes+l.val<g.columns := fun h' => (h.mp h').elim hj' no
        rw [show rhs M sel start width l i j=0 by simp [rhs,hn]]
        exact hZero _ hi _ (by omega) hl

end WMI.TensorPrune.SchurTile
