import WMI.PivotReverseVScan

namespace WMI.PivotCache.ReverseV
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H p d : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {s t : State b} {hb : 2^H≤b}

def Factor (e : F ≃ Fin q) (s : State b) (p H : ℕ) (f : Fin n→F) (hb : 2^H≤b) :=
  ∀ i, Enc (Packed.Image.codec e) s (word b (p+(i.val/(2^H))*q))
    ⟨i.val%(2^H),(Nat.mod_lt _ (Nat.two_pow_pos H)).trans_le hb⟩ (f i)

omit [Field F] in
private theorem push_length (C : Cache F r n) (o : Outer F r n) :
    (C.push o).history.length=C.history.length+1 := by simp [Cache.push]

omit [Field F] in
private theorem push_old (C : Cache F r n) (o : Outer F r n)
    (j : Fin (C.push o).history.length) (hj : j.val<C.history.length) (i : Fin n) :
    (C.push o).right j i=C.right ⟨j.val,hj⟩ i := by
  have hl : j.val < (C.history++[o]).length := j.isLt
  change ((C.history++[o])[j.val]'hl).v i=C.history[j.val].v i
  rw [List.getElem_append_left hj]

omit [Field F] in
private theorem push_new (C : Cache F r n) (o : Outer F r n)
    (j : Fin (C.push o).history.length) (hj : j.val=C.history.length) (i : Fin n) :
    (C.push o).right j i=o.v i := by
  have k : j.val < (C.history++[o]).length := j.isLt
  change ((C.history++[o])[j.val]'k).v i=o.v i
  rw [List.getElem_append_right (by omega)]
  simp only [show j.val-C.history.length=0 by omega,List.getElem_singleton]

theorem slot_bound {k : ℕ} (hk : k≤r) :
    (k/(2^H))*q+q≤stride r q H := by
  have t := PanelWalk.covers (Nat.two_pow_pos H) (⟨k,by omega⟩ : Fin (r+1))
  have a := Nat.mul_le_mul_right q (Nat.succ_le_of_lt t)
  rw [Nat.succ_mul] at a
  exact a

private theorem dst_order {i j k h : ℕ} (_hi : i<n) (_hj : j<n) (kFit : k≤r) (hl : h≤k)
    (hij : i≠j ∨ h/(2^H)<k/(2^H)) :
    d+i*stride r q H+(h/(2^H))*q+q ≤ d+(k/(2^H))*q+j*stride r q H ∨
    d+(k/(2^H))*q+j*stride r q H+q ≤ d+i*stride r q H+(h/(2^H))*q := by
  let ds := stride r q H
  have ks : (k/(2^H))*q+q≤ds := slot_bound kFit
  have hs : (h/(2^H))*q+q≤ds := slot_bound (hl.trans kFit)
  have has : h/(2^H)≤k/(2^H) := Nat.div_le_div_right hl
  rcases lt_trichotomy i j with lt | eq | gt
  · have a := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at a
    exact Or.inl (by change d+i*ds+(h/(2^H))*q+q≤d+(k/(2^H))*q+j*ds;omega)
  · subst j
    have h' := hij.resolve_left (by simp)
    have a := Nat.mul_le_mul_right q (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at a
    exact Or.inl (by omega)
  · have a := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at a
    exact Or.inr (by change d+(k/(2^H))*q+j*ds+q≤d+i*ds+(h/(2^H))*q;omega)

omit [Field F] in
theorem append (A : Port s p d (stride r q H) n C.history.length H) (o : Outer F r n)
    (D : Image e C s d H hb) (source : Factor e s p H o.v hb) (hk : C.history.length≤r)
    (rk : C.history.length<2^b)
    (R : ScanRoom b q p (d+(C.history.length/(2^H))*q) (stride r q H) 0 n H) :
    ∃ t, Exec (code q) s (ticks q n) t ∧ Image e (C.push o) t d H hb ∧
      Gather.RectFrame s t (d+(C.history.length/(2^H))*q) (stride r q H) n q := by
  obtain ⟨t,run,E,G⟩ := packed A rk R
  let k := C.history.length
  let ds := stride r q H
  change ScanEffect s t p (d+(k/(2^H))*q) ds 0 n q H (k%(2^H)) at E
  change Gather.RectFrame s t (d+(k/(2^H))*q) ds n q at G
  have wordFit (a : Fin n) {h : ℕ} (hg : h≤k) (z : F) :
      d+a.val*ds+(h/(2^H))*q+(e z).val<2^b := by
    have f := R.out
    change d+(k/(2^H))*q+n*ds≤2^b at f
    have hq := slot_bound (q:=q) (H:=H) (hg.trans hk)
    have a' := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at a'
    have := (e z).isLt
    omega
  refine ⟨t,run,?_,G⟩
  intro j a z
  have jj : j.val<C.history.length+1 := by simpa only [push_length] using j.isLt
  have hj : j.val≤k := by omega
  have da : j.val%(2^H)<b := (Nat.mod_lt _ (Nat.two_pow_pos H)).trans_le hb
  have sa : a.val%(2^H)<b := (Nat.mod_lt _ (Nat.two_pow_pos H)).trans_le hb
  rw [hit,RowMajor.slot_word]
  change bit (t.mem (word b (d+a.val*ds+(j.val/(2^H))*q+(e z).val))) (j.val%(2^H))=true ↔ _
  have ee := E a.val a.isLt (e z).val (e z).isLt
  simp only [Nat.zero_add] at ee
  rw [show d+(k/(2^H))*q+a.val*ds+(e z).val=d+a.val*ds+(k/(2^H))*q+(e z).val by ring] at ee
  by_cases eq : j.val=k
  · have ka : k%(2^H)<b := (Nat.mod_lt _ (Nat.two_pow_pos H)).trans_le hb
    rw [eq,ee,changeBit_at _ _ ka sa ka,ite_eq_left rfl,push_new C o j eq]
    simpa only [bit,hit,RowMajor.slot_word] using source a z
  · have hlo : j.val<k := by omega
    rw [push_old C o j hlo]
    have old := D ⟨j.val,hlo⟩ a z
    rw [hit,RowMajor.slot_word] at old
    by_cases same : j.val/(2^H)=k/(2^H)
    · have diff : j.val%(2^H)≠k%(2^H) := by
        intro h
        have y := Nat.div_add_mod j.val (2^H)
        have z := Nat.div_add_mod k (2^H)
        rw [same,h] at y
        exact eq (y.symm.trans z)
      have ka : k%(2^H)<b := (Nat.mod_lt _ (Nat.two_pow_pos H)).trans_le hb
      rw [same,ee,changeBit_at _ _ da sa ka,ite_eq_right diff]
      simpa only [same,bit,ds] using old
    · have fk := wordFit a hj z
      have look : t.mem (word b (d+a.val*ds+(j.val/(2^H))*q+(e z).val))=
          s.mem (word b (d+a.val*ds+(j.val/(2^H))*q+(e z).val)) := by
        apply G
        intro i hi
        rw [word_exact fk]
        have ct : j.val/(2^H)≤k/(2^H) := Nat.div_le_div_right hj
        have h': a.val≠i ∨ j.val/(2^H)<k/(2^H) := Or.inr (lt_of_le_of_ne ct same)
        have v := dst_order (q:=q) (n:=n) (H:=H) (d:=d) a.isLt hi hk hj h'
        have zz := (e z).isLt
        change d+a.val*ds+(j.val/(2^H))*q+q≤d+(k/(2^H))*q+i*ds ∨
          d+(k/(2^H))*q+i*ds+q≤d+a.val*ds+(j.val/(2^H))*q at v
        omega
      rw [look]
      exact old

end WMI.PivotCache.ReverseV
