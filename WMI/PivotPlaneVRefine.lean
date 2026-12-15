import WMI.PivotPlaneVAppend
import WMI.PivotMirror

/-! # Cache-level boundary of the packed V append -/
namespace WMI.PivotCache.PlaneVRefine
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneFlush WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n L : ℕ} {s t : State b}
variable (enc : F ≃ Fin q) (C : Cache F r n) (G : Geometry b)

/-- Explicit scratch budget. Persistent search, slot-map and cache metadata
registers fall within the guarded complement. -/
def Preserved (z : Reg) : Prop :=
  (6≤z.val ∧ z.val<146) ∨ (160≤z.val ∧ z.val<175) ∨ z.val=178 ∨ z.val=179 ∨
  (192≤z.val ∧ z.val<239) ∨ z.val=251 ∨ z.val=252 ∨ z.val=255

theorem saves (z : Reg) (h : Preserved z) :
    Rows.saves z (PlaneVAppend.code enc) = true := by
  unfold Preserved at h
  have hn (a : Reg) (ha : ¬Preserved a) : z ≠ a := by intro e; subst a; exact ha h
  have hT : Rows.saves z (PlaneTerm.code enc) = true := by
    simp [PlaneTerm.code,PlaneTerm.mulSetup,PlaneTerm.addSetup,block,Rows.saves,Rows.silent,
      PlaneCell.packed_saves _ _ z (by omega),PlaneCell.saves enc z (by omega) (by omega),
      hn 0 (by unfold Preserved; decide),hn 1 (by unfold Preserved; decide),
      hn 2 (by unfold Preserved; decide),hn 146 (by unfold Preserved; decide),
      hn 148 (by unfold Preserved; decide),hn 149 (by unfold Preserved; decide)]
  have hD : Rows.saves z (PlaneDot.code enc) = true := by
    simp [PlaneDot.code,PlaneDot.loop,PlaneDot.next,PlaneDot.copySetup,PlaneDot.loopSetup,
      StrideCopy.code,StrideCopy.body,block,Rows.saves,Rows.silent,hT,
      hn 155 (by unfold Preserved; decide),hn 156 (by unfold Preserved; decide),
      hn 157 (by unfold Preserved; decide),hn 158 (by unfold Preserved; decide),
      hn 159 (by unfold Preserved; decide),hn 183 (by unfold Preserved; decide),
      hn 184 (by unfold Preserved; decide),hn 185 (by unfold Preserved; decide),
      hn 187 (by unfold Preserved; decide)]
  have hV : Rows.saves z (PlaneVRow.code enc) = true := by
    simp [PlaneVRow.code,PlaneVRow.bump,block,Rows.saves,Rows.silent,hD,
      hn 175 (by unfold Preserved; decide),hn 177 (by unfold Preserved; decide),
      hn 180 (by unfold Preserved; decide),hn 183 (by unfold Preserved; decide),
      hn 191 (by unfold Preserved; decide)]
  simp [PlaneVAppend.code,PlaneVAppend.head,PlaneVAppend.prepareTail,block,Rows.saves,Rows.silent,hV,
    Tail.saves enc z (by omega),
    hn 175 (by unfold Preserved; decide),hn 176 (by unfold Preserved; decide),
    hn 177 (by unfold Preserved; decide),hn 180 (by unfold Preserved; decide),
    hn 181 (by unfold Preserved; decide),hn 182 (by unfold Preserved; decide),hn 183 (by unfold Preserved; decide),
    hn 186 (by unfold Preserved; decide),hn 188 (by unfold Preserved; decide),
    hn 189 (by unfold Preserved; decide),hn 191 (by unfold Preserved; decide),
    hn 239 (by unfold Preserved; decide),hn 240 (by unfold Preserved; decide),
    hn 241 (by unfold Preserved; decide),hn 253 (by unfold Preserved; decide)]

theorem old_right (i : Fin r) (enter col : Fin n) (j : Fin (C.push (C.prepare i enter)).history.length)
    (h : j.val < C.history.length) :
    (C.push (C.prepare i enter)).right j col = C.right ⟨j.val,h⟩ col := by
  change (C.history++[C.prepare i enter])[j.val].v col = C.history[j.val].v col
  rw [List.getElem_append_left h]

theorem fresh_right (i : Fin r) (enter col : Fin n) (j : Fin (C.push (C.prepare i enter)).history.length)
    (h : ¬j.val < C.history.length) :
    (C.push (C.prepare i enter)).right j col = C.eval i col := by
  have hj : j.val < C.history.length+1 := by
    simpa [Cache.push] using j.isLt
  have hEq : j.val=C.history.length := by omega
  change (C.history++[C.prepare i enter])[j.val].v col=C.eval i col
  rw [List.getElem_append_right (Nat.le_of_not_lt h),List.getElem_singleton]
  rfl

/-- Old V terms are protected by the frame; the new term has the exact
current pivot row on live lanes and encoded field zero on tail lanes. -/
theorem right_after {hL : 0<L} {hb : L≤b} (H : Resident enc C s hL hb G)
    (i : Fin r) (enter : Fin n) (V : PlaneVAppend.Row enc C G t i L)
    (Fr : PlaneVRow.Frame s t (PlaneVAppend.dst C G) G.scratch (G.scratch+q) (Rows.parts n L) q) :
    ∀ (term : Fin (C.push (C.prepare i enter)).history.length) (p : Fin (Rows.parts n L))
      (lane : Fin b), lane.val<L →
      Enc (Image.codec enc) t (word b (G.pR+term.val*G.sR+p.val*q)) lane
        (Gather.rightOperand (C.push (C.prepare i enter)) 0 L (Rows.parts n L) lane term p) := by
  intro j p lane hLane
  by_cases h : j.val<C.history.length
  · let t' : Fin C.history.length := ⟨j.val,h⟩
    have hFactor : Enc (Image.codec enc) s (word b (G.pR+j.val*G.sR+p.val*q)) lane
        (Gather.rightOperand C 0 L (Rows.parts n L) lane t' p) := H.factors.right t' p lane hLane
    have hpol := Nat.mul_le_mul_right G.sR (Nat.succ_le_of_lt h)
    have hpol' := Nat.mul_le_mul_right q (Nat.succ_le_of_lt p.isLt)
    rw [Nat.succ_mul] at hpol hpol'
    have hfit := H.room.rightFit
    have hw := H.room.rightStride
    have hdst := H.room.dstFit
    have hs := H.room.scratchFit
    have hOff := G.offset.isLt 
    have he := PlaneTerm.enc_keep enc (by omega)
      (fun w h₀ h₁ => Fr w (Or.inl (by unfold PlaneVAppend.dst; omega))
        (Or.inl (by omega)) (Or.inl (by omega))) hFactor
    unfold Gather.rightOperand
    simp only [Matrix.of_apply]
    by_cases hz : Gather.packetIndex 0 L p.val lane.val < n
    · rw [dite_eq_left hz,old_right C i enter _ j h]
      unfold Gather.rightOperand at he
      simpa [hz] using he
    · rw [dite_eq_right hz]
      unfold Gather.rightOperand at he
      simpa [hz] using he
  · have hj : j.val<C.history.length+1 := by simpa [Cache.push] using j.isLt
    have hEq : j.val=C.history.length := by omega
    unfold Gather.rightOperand
    simp only [Matrix.of_apply]
    rw [hEq]
    change Enc (Image.codec enc) t (word b (PlaneVAppend.dst C G+p.val*q)) lane _
    by_cases hz : Gather.packetIndex 0 L p.val lane.val < n
    · rw [dite_eq_left hz,fresh_right C i enter _ j h]
      have hp := V p lane hLane
      rw [dite_eq_left (show p.val*L+lane.val<n by simpa [Gather.packetIndex] using hz)] at hp
      simpa [Gather.packetIndex] using hp
    · rw [dite_eq_right hz]
      have h' : ¬ p.val*L+lane.val<n := by simpa [Gather.packetIndex] using hz
      simpa [h',PlaneVAppend.Row] using V p lane hLane

theorem cost_bound (q k packets : ℕ) (hp : 0<packets) :
    PlaneVAppend.cost q k packets ≤ (67+28*q+24*q*q)*(k+1)*packets := by
  let A := 31+6*q
  let B := 16+7*q
  let D := 20+15*q+24*q*q
  have eq : PlaneVAppend.cost q k packets=A+(B+D*k)*packets := by
    unfold A B D PlaneVAppend.cost PlaneVRow.ticks PlaneDot.ticks PlaneDot.loopTicks PlaneTerm.ticks
    ring
  rw [eq]
  have hA : A ≤ A*packets := by simpa using Nat.mul_le_mul_left A hp
  refine (Nat.add_le_add_right hA _).trans ?_
  rw [← Nat.add_mul]
  have hf : A+B+D=67+28*q+24*q*q := by unfold A B D; ring
  rw [← hf]
  have hD := Nat.mul_le_mul_right k (show D≤A+B+D by omega)
  have hk : A+(B+D*k)≤(A+B+D)*(k+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  exact Nat.mul_le_mul_right packets hk

theorem more_room {u : ℕ} {hL : 0<L} {hb : L≤b}
    (H : Mirror.Ready enc C s hL hb u) (hk : C.history.length≤r) :
    PlaneVAppend.MoreRoom C (Mirror.layout b u q r n L) q := by
  have hparts : Rows.parts n L*q ≤ n*q := Nat.mul_le_mul_right q (Rows.parts_le hL)
  have hp := Nat.mul_le_mul (Nat.succ_le_succ hk) hparts
  have hoff := H.fit
  have hq := (enc (0:F)).isLt
  have hn := Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt hq)
  have hn' : n*q≤(r+1)*(n*q) := by simpa using Nat.mul_le_mul_right (n*q) (show 1≤r+1 by omega)
  unfold Start.offset Start.spare Start.scratch Start.address at hoff
  refine ⟨by unfold Mirror.layout Start.geometry Start.right; rfl,?_,?_,?_,?_,?_⟩
  · simp only [Mirror.layout,Start.geometry,Start.address,Rows.stride]
    exact Nat.add_le_add_left hp _
  · change Start.scratch (Mirror.head u r) q r n L+2*q ≤
      (word b (Start.offset (Mirror.head u r) q r n L)).val
    rw [word_exact H.fit]
    unfold Start.offset Start.spare
    omega
  · omega
  · rw [Nat.succ_mul] at hoff
    omega
  · omega

end WMI.PivotCache.PlaneVRefine

