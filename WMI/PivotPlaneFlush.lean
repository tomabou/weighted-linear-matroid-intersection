import WMI.PivotPlaneRect
import WMI.PackedAccelerated

/-!
# Patching and committing a resident packed dictionary
A completed panel represents the updated dictionary on precisely its own
column packets. Other panels retain their current values. The logical
factor list is dropped only after all column packets have been updated.
No lane-unpacking loop is used.
-/
namespace WMI.PivotCache.PlaneFlush
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneRect

variable {F : Type} [Field F] {b q r n addr src scratch cols packets L ds ss done : ℕ}
variable {s t : State b} (enc : F ≃ Fin q) (C : Cache F r n)

def lane (j : Fin n) (hL : 0 < L) (hb : L ≤ b) : Fin b :=
  ⟨j.val%L,(Nat.mod_lt _ hL).trans_le hb⟩

/-- Old columns outside the completed prefix, new columns inside it. -/
def StateOf (s : State b) (hL : 0 < L) (hb : L ≤ b) (addr ds done : ℕ) : Prop :=
  ∀ (i : Fin r) (j : Fin n),
    Enc (Image.codec enc) s (word b (addr+i.val*ds+(j.val/L)*q)) (lane j hL hb)
      (if j.val/L < done then C.eval i j else C.base i j)

def Panel (s : State b) (hL : 0 < L) (hb : L ≤ b)
    (src ss done cols : ℕ) : Prop :=
  ∀ (i : Fin r) (j : Fin n), done ≤ j.val/L → j.val/L < done+cols →
    Enc (Image.codec enc) s (word b (src+i.val*ss+(j.val/L-done)*q))
      (lane j hL hb) ((C.left*C.right) i j)

/-- The per-lane rectangular matrix product supplied by Transfer or by the
finished accelerated kernel has exactly the cache correction semantics. -/
theorem of_product (hL : 0 < L) (hb : L ≤ b)
    (h : ∀ lane : Fin b, lane.val < L → ∀ (i : Fin r) (j : Fin cols),
      Enc (Image.codec enc) s (word b (src+i.val*ss+j.val*q)) lane
        ((C.left * MatrixTape.slice cols C.right (done*L) L lane) i j)) :
    Panel enc C s hL hb src ss done cols := by
  intro i j hj hj'
  let lane' := lane j hL hb
  let col : Fin cols := ⟨j.val/L-done,by omega⟩
  have h' := h lane' (Nat.mod_lt _ hL) i col
  have hcol : MatrixTape.column (done*L) L col lane' = j.val := by
    change done*L+(j.val/L-done)*L+j.val%L=j.val
    rw [← Nat.add_mul,Nat.add_sub_of_le hj,Nat.mul_comm (j.val/L),Nat.div_add_mod]
  have hh : MatrixTape.column (done*L) L col lane' < n := by simp [hcol]
  rw [MatrixTape.slice_mul,dite_eq_left hh] at h'
  have hEq : (⟨MatrixTape.column (done*L) L col lane',hh⟩ : Fin n)=j :=
    Fin.ext hcol
  rwa [hEq] at h'

/-- Execute and commit one panel, preserving its complement and the
entire source product. The column horizon is measured in packed words. -/
theorem panel_exec (hL : 0 < L) (hb : L ≤ b)
    (hpack : ∀ j : Fin n, j.val/L < packets)
    (hds : packets*q ≤ ds) (hq : done+cols ≤ packets)
    (hscratch : addr+r*ds ≤ scratch) 
    (R : Registers s (addr+done*q) src scratch r cols ds ss)
    (Q : Room b q (addr+done*q) src scratch r cols ds ss)
    (base : StateOf enc C s hL hb addr ds done)
    (part : Panel enc C s hL hb src ss done cols) :
    ∃ t, Exec (rect enc) s (rectCost q r cols) t ∧
      RectFrame s t (addr+done*q) ds r cols q scratch ∧
      StateOf enc C t hL hb addr ds (done+cols) := by
  obtain ⟨t,he,hF,hE⟩ := rect_exec enc R Q
  refine ⟨t,he,hF,?_⟩
  intro i j
  let z := j.val/L
  have hz : z < packets := hpack j
  have hzi := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hz)
  rw [Nat.succ_mul] at hzi
  by_cases hy : done≤z ∧ z<done+cols
  · let k := z-done
    have hk : k<cols := by unfold k; omega
    have E := hE i.val i.isLt k hk (lane j hL hb) (C.base i j) ((C.left*C.right) i j)
    have hpos : addr+done*q+i.val*ds+k*q=addr+i.val*ds+z*q := by
      calc
        _ = addr+i.val*ds+(done+k)*q := by ring
        _ = _ := by simp [k,Nat.add_sub_of_le hy.1]
    have b' := base i j
    change Enc (Image.codec enc) s (word b (addr+i.val*ds+z*q)) (lane j hL hb)
      (if z<done then C.eval i j else C.base i j) at b'
    rw [ite_eq_right (Nat.not_lt_of_ge hy.1)] at b'
    rw [hpos] at E
    change Enc (Image.codec enc) t (word b (addr+i.val*ds+z*q)) (lane j hL hb)
      (if z<done+cols then C.eval i j else C.base i j)
    rw [ite_eq_left hy.2,C.product]
    exact E b' (part i j hy.1 hy.2)
  · have hcut : z < done ∨ done+cols ≤ z := by omega
    have hif : (z<done+cols) = (z<done) := by apply propext; omega
    have hDone := Nat.mul_le_mul_right q hq
    rw [Nat.add_mul] at hDone
    have hrow := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hrow
    have hfit := Q.dfit
    have hsp := Q.tfit
    change Enc (Image.codec enc) t (word b (addr+i.val*ds+z*q)) (lane j hL hb)
      (if z<done+cols then C.eval i j else C.base i j)
    simp only [hif]
    intro x
    unfold hit
    rw [show slot (Image.codec enc) (word b (addr+i.val*ds+z*q)) x =
      word b (addr+i.val*ds+z*q+(enc x).val) from wAdd _ _]
    have hx := (enc x).isLt
    have hw : addr+i.val*ds+z*q+(enc x).val < 2^b := by omega
    have hval := word_exact hw
    rw [hF _ (by
      intro a ha
      rw [hval]
      rcases Nat.lt_trichotomy a i.val with h₀|he|h₁
      · right
        have hm := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt h₀)
        rw [Nat.succ_mul] at hm
        omega
      · subst a
        rcases hcut with hz'|hz'
        · left
          have hh := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hz')
          rw [Nat.succ_mul] at hh
          omega
        · right
          have hh := Nat.mul_le_mul_right q hz'
          rw [Nat.add_mul] at hh
          omega
      · left
        have hm := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt h₁)
        rw [Nat.succ_mul] at hm
        omega) (Or.inl (by rw [hval]; omega))]
    have b' := base i j x
    unfold hit at b'
    rw [show slot (Image.codec enc) (word b (addr+i.val*ds+j.val/L*q)) x =
      word b (addr+i.val*ds+j.val/L*q+(enc x).val) from wAdd _ _] at b'
    exact b'

/-- Join the actual product's return ABI: its physical address and row
stride are in r149/r150. The cached dictionary uses an independent stride. -/
structure ResultArgs (s : State b) (dst src scratch r cols ds ss : ℕ) : Prop where
  left : s.reg 140 = word b dst
  right : s.reg 149 = word b src
  dStride : s.reg 142 = word b ds
  sStride : s.reg 150 = word b ss
  rows : s.reg 144 = word b r
  cols : s.reg 145 = word b cols
  temp : s.reg 146 = word b scratch
  one : s.reg 147 = word b 1

def stitch : List Op := [.mov 141 149,.mov 143 150]
def afterProduct : Cmd := .seq (block stitch) (rect enc)

theorem append_product (hL : 0 < L) (hb : L ≤ b) (hpack : ∀ j : Fin n, j.val/L < packets)
    (hds : packets*q ≤ ds) (hq : done+cols ≤ packets)
    (hscratch : addr+r*ds ≤ scratch)
    (R : ResultArgs s (addr+done*q) src scratch r cols ds ss)
    (Q : Room b q (addr+done*q) src scratch r cols ds ss)
    (base : StateOf enc C s hL hb addr ds done)
    (part : Panel enc C s hL hb src ss done cols) :
    ∃ t, Exec (afterProduct enc) s (2+rectCost q r cols) t ∧
      RectFrame s t (addr+done*q) ds r cols q scratch ∧
      StateOf enc C t hL hb addr ds (done+cols) := by
  let u := execute stitch s
  have H : Registers u (addr+done*q) src scratch r cols ds ss :=
    ⟨R.left,R.right,R.dStride,R.sStride,R.rows,R.cols,R.temp,R.one⟩
  obtain ⟨t,he,hf,hO⟩ := panel_exec enc C hL hb hpack hds hq hscratch H Q base part
  exact ⟨t,.seq (block_exec _ _) he,hf,hO⟩

/-- Sequential composition with a proved packed product. Concretely its
encodings are returned by the same Word-RAM execution that is charged. -/
theorem after_kernel {f : Cmd} {k : ℕ} {u : State b}
    (he : Exec f s k u) (hL : 0 < L) (hb : L ≤ b) (hpack : ∀ j : Fin n, j.val/L < packets)
    (hds : packets*q ≤ ds) (hq : done+cols ≤ packets)
    (hscratch : addr+r*ds ≤ scratch)
    (R : ResultArgs u (addr+done*q) src scratch r cols ds ss)
    (Q : Room b q (addr+done*q) src scratch r cols ds ss)
    (base : StateOf enc C u hL hb addr ds done)
    (prod : ∀ x : Fin b, x.val<L → ∀ (i : Fin r) (j : Fin cols),
      Enc (Image.codec enc) u (word b (src+i.val*ss+j.val*q)) x
        ((C.left * MatrixTape.slice cols C.right (done*L) L x) i j)) :
    ∃ t, Exec (.seq f (afterProduct enc)) s (k+(2+rectCost q r cols)) t ∧
      RectFrame u t (addr+done*q) ds r cols q scratch ∧
      StateOf enc C t hL hb addr ds (done+cols) := by
  obtain ⟨t,ht,hf,hs⟩ := append_product enc C hL hb hpack hds hq hscratch R Q base
    (of_product enc C hL hb prod)
  exact ⟨t,.seq he ht,hf,hs⟩

def reset : Cmd := .op (.lit 85 0)

theorem commit (enc : F ≃ Fin q) (C : Cache F r n) {s : State b} {addr ds done : ℕ}
    {hL : 0 < L} {hb : L ≤ b} (hpack : ∀ j : Fin n, j.val/L < done)
    (base : StateOf enc C s hL hb addr ds done) :
    ∃ t, Exec reset s 1 t ∧ t.reg 85 = word b 0 ∧ t.mem = s.mem ∧
      StateOf enc C.flush t hL hb addr ds 0 := by
  refine ⟨s.put 85 (word b 0),.op,by simp,rfl,?_⟩
  intro i j x
  have H := base i j x
  rw [ite_eq_left (hpack j)] at H
  rw [ite_eq_right (Nat.not_lt_zero _)]
  rw [show C.flush.base i j = C.eval i j from (congrFun (congrFun C.product i) j).symm]
  exact H

end WMI.PivotCache.PlaneFlush

