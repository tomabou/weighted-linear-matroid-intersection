import WMI.PackedTileFront

/-! Refine the exact physical scatter by one prefix extension. All
other result coordinates remain bit-for-bit unchanged. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Walk
variable {F : Type} [Field F] {b q p k w i j h a d c U V C tmp tile lease : ℕ}
variable {s t : State b} {enc : F ≃ Fin q}

omit [Field F] in theorem address_tile (R : i+a ≤ p) (J : j+c ≤ w)
    (r : Fin a) (z : Fin c) :
    dest C i j w q+r.val*(w*q)+z.val*q =
      C+(subIndex R r).val*(w*q)+(subIndex J z).val*q := by
  unfold dest subIndex
  simp only
  ring

omit [Field F] in private theorem before_end {cols : ℕ} {z : Fin cols} (v : Fin q) :
    z.val*q+v.val < cols*q := by
  have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt z.isLt)
  rw [Nat.succ_mul] at h
  omega

omit [Field F] in theorem outside_slice (W : WholeRoom b q p k w U V C tmp tile lease)
    (G : Slice p k w i j h a d c)
    (r : Fin p) (z : Fin w) (v : Fin q)
    (notIn : ¬(i ≤ r.val ∧ r.val < i+a ∧ j ≤ z.val ∧ z.val < j+c)) :
    let addr := C+r.val*(w*q)+z.val*q+v.val
    (addr < 2^b) ∧
    (∀ x < a, addr < dest C i j w q+x*(w*q) ∨ dest C i j w q+x*(w*q)+c*q ≤ addr) ∧
    addr < tmp ∧ addr < tile := by
  intro addr
  have Z := before_end (z:=z) v
  have pcap := Nat.mul_le_mul_right (w*q) (Nat.succ_le_of_lt r.isLt)
  rw [Nat.succ_mul] at pcap
  have below : addr < C+p*(w*q) := by unfold addr;omega
  have tmp' : addr < tmp := by
    have hg := W.guard
    nlinarith
  have tile' : addr < tile := tmp'.trans_le ((Nat.le_add_right _ _).trans W.padding)
  refine ⟨tile'.trans (by have := W.space;omega),?_,tmp',tile'⟩
  intro x hx
  by_cases lo : r.val < i+x
  · left
    have E := Nat.mul_le_mul_right (w*q) (Nat.succ_le_of_lt lo)
    rw [Nat.succ_mul] at E
    unfold addr dest
    nlinarith
  · by_cases hi : i+x < r.val
    · right
      have E := Nat.mul_le_mul_right (w*q) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at E
      have F := Nat.mul_le_mul_right q G.cols
      unfold addr dest
      nlinarith
    · have eq : r.val=i+x := by omega
      have no : z.val < j ∨ j+c ≤ z.val := by omega
      rcases no with h|h
      · left
        have H := Nat.mul_le_mul_right q (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at H
        have := v.isLt
        unfold addr dest
        rw [eq]
        nlinarith
      · right
        have H := Nat.mul_le_mul_right q h
        unfold addr dest
        rw [eq]
        nlinarith

set_option maxHeartbeats 1200000 in
theorem apply_prefix_lane (W : WholeRoom b q p k w U V C tmp tile lease)
    (G : Slice p k w i j h a d c) (frame : Foot s t i j a c w q C tmp tile lease)
    {l : Fin b} {A : Matrix (Fin p) (Fin k) F} {B : Matrix (Fin k) (Fin w) F}
    (old : Call.RowsAt enc s l C (w*q)
      (fun r z => productPrefix A B (prefixDone k i a j c h r.val z.val) r z))
    (inside : Call.RowsAt enc t l (dest C i j w q) (w*q)
      (prefixTile A B (h+d) G.rows G.cols)) :
    Call.RowsAt enc t l C (w*q)
      (fun r z => productPrefix A B (prefixDone k i a j c (h+d) r.val z.val) r z) := by
  intro r z
  by_cases active : i ≤ r.val ∧ r.val < i+a ∧ j ≤ z.val ∧ z.val < j+c
  · let ri : Fin a := ⟨r.val-i,by omega⟩
    let cj : Fin c := ⟨z.val-j,by omega⟩
    have er : subIndex G.rows ri=r := by
      apply Fin.ext
      change i+(r.val-i)=r.val
      omega
    have ec : subIndex G.cols cj=z := by
      apply Fin.ext
      change j+(z.val-j)=z.val
      omega
    have out := inside ri cj
    rw [address_tile G.rows G.cols,er,ec] at out
    simpa only [prefixTile,er,ec,prefixDone,ite_eq_left active] using out
  · intro x
    let addr := C+r.val*(w*q)+z.val*q+(enc x).val
    have P := outside_slice W G r z (enc x) active
    have ew : (word b addr).val=addr := word_exact P.1
    have F' := frame (word b addr) (by rw [ew];exact P.2.1)
      (Or.inl (by rw [ew];exact P.2.2.1)) (Or.inl (by rw [ew];exact P.2.2.2))
    have H := old r z x
    rw [hit,RowMajor.slot_word] at H ⊢
    rw [F']
    simpa only [prefixDone,ite_eq_right active] using H

end WMI.Packed.Tile
