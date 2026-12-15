import WMI.PivotPlaneVRefine

/-! # Physical frame of a resident packed cache -/
namespace WMI.PivotCache.MirrorFrame
open WMI.RAM WMI.Packed WMI.PivotCache.FlushBoot WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q r n L u : ℕ} {s t : State b} {e : F ≃ Fin q}
  {C : Cache F r n} {hL : 0<L} {hb : L≤b}

def low (u q r n L k : ℕ) := Start.right (Mirror.head u r) q r + k*Rows.stride n q L

def Saved (s t : State b) (u q r n L k : ℕ) : Prop :=
  ∀ a : Word b, (u≤a.val ∧ a.val<low u q r n L k) ∨
    (Start.address (Mirror.head u r) q r n ≤ a.val ∧
      a.val<Start.scratch (Mirror.head u r) q r n L) ∨
    (Mirror.table u q r n L ≤ a.val ∧
      a.val<Mirror.table u q r n L+FieldInit.span q) → t.mem a=s.mem a

omit [Field F] in
theorem cells {xs : List F} {p : ℕ} (h : Word.Cells e s p xs)
    (fit : p+xs.length ≤ 2^b)
    (keep : ∀ a : Word b, p≤a.val → a.val<p+xs.length → t.mem a=s.mem a) :
    Word.Cells e t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨v,vs⟩ := h
    refine ⟨?_,ih vs (by simp at fit; omega) ?_⟩
    · rw [keep _ (by rw [word_exact (by simp at fit; omega)]) (by
        rw [word_exact (by simp at fit; omega)]
        simp)]
      exact v
    · intro a h₁ h₂
      apply keep a (by omega)
      simp
      omega

theorem keepCap (H : Mirror.Ready e C s hL hb u) (hk : C.history.length≤r+1)
    (fr : Saved s t u q r n L C.history.length)
    (anch : Anchors t (Mirror.layout b u q r n L) r (Rows.parts n L))
    (count : t.reg 85 = word b C.history.length) : Mirror.Ready e C t hL hb u := by
  let G := Mirror.layout b u q r n L
  have R := H.packed.room
  change PanelCallback.Room q r C.history.length (Rows.parts n L) G.pL G.sL G.pR G.sR
    G.addr G.ds G.scratch G.offset.val at R
  have lp := R.leftFit
  have rp := R.rightFit
  have dp := R.dstFit
  have sp := R.scratchFit
  have wf := G.offset.isLt
  have hlow : low u q r n L C.history.length=G.pR+C.history.length*G.sR := rfl
  have hhi : u+r*(r+1)=G.pL := rfl
  have hleft : G.pL+r*G.sL=G.pR := rfl
  have hpL : u≤G.pL := by omega
  have hpR : u≤G.pR := by omega
  have hs := R.leftStride
  have hs' := R.rightStride
  have hs'' := R.dstStride
  have hdest : G.addr=Start.address (Mirror.head u r) q r n := rfl
  have hscratch : G.scratch=Start.scratch (Mirror.head u r) q r n L := rfl
  refine ⟨⟨anch,count,R,?_,⟨?_,?_⟩⟩,H.fit,?_,
    H.tables.frame ((Mirror.table_end u q r n L).trans H.fit.le)
      (fun a ha hc => fr a (Or.inr (Or.inr ⟨ha,hc⟩)))⟩
  · intro i j
    change Enc (Image.codec e) t (word b (G.addr+i.val*G.ds+(j.val/L)*q)) (lane j hL hb)
      (if j.val/L<0 then C.eval i j else C.base i j)
    have hi := Nat.mul_le_mul_right G.ds (Nat.succ_le_of_lt i.isLt)
    have hp := PanelWalk.covers hL j
    have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hp)
    rw [Nat.succ_mul] at hi hj
    exact PlaneTerm.enc_keep e (by omega) (fun a ha hb =>
      fr a (Or.inr (Or.inl ⟨by omega,by omega⟩))) (H.packed.base i j)
  · intro i k l hl
    change Enc (Image.codec e) t (word b (G.pL+i.val*G.sL+k.val*q)) l (C.left i k)
    have hi := Nat.mul_le_mul_right G.sL (Nat.succ_le_of_lt i.isLt)
    have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt k.isLt)
    rw [Nat.succ_mul] at hi hj
    exact PlaneTerm.enc_keep e (by omega) (fun a ha hb =>
      fr a (Or.inl ⟨by omega,by omega⟩)) (H.packed.factors.left i k l hl)
  · intro k j l hl
    change Enc (Image.codec e) t (word b (G.pR+k.val*G.sR+j.val*q)) l
      (Gather.rightOperand C 0 L (Rows.parts n L) l k j)
    have hi := Nat.mul_le_mul_right G.sR (Nat.succ_le_of_lt k.isLt)
    have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hi hj
    exact PlaneTerm.enc_keep e (by omega) (fun a ha hb =>
      fr a (Or.inl ⟨by omega,by omega⟩)) (H.packed.factors.right k j l hl)
  · intro i
    have hi := Nat.mul_le_mul_right (r+1) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    refine cells (H.old i) ?_ (fun a ha hb => fr a (Or.inl ⟨by omega,?_⟩))
    all_goals simp only [List.length_map] at *
    all_goals omega

theorem keep (H : Mirror.Ready e C s hL hb u) (hk : C.history.length≤r)
    (fr : Saved s t u q r n L C.history.length)
    (anch : Anchors t (Mirror.layout b u q r n L) r (Rows.parts n L))
    (count : t.reg 85 = word b C.history.length) : Mirror.Ready e C t hL hb u :=
  keepCap H (by omega) fr anch count

theorem uniform (H : Mirror.Ready e C s hL hb u) (hk : C.history.length≤r)
    (fr : ∀ a : Word b, u≤a.val → t.mem a=s.mem a)
    (anch : Anchors t (Mirror.layout b u q r n L) r (Rows.parts n L))
    (count : t.reg 85 = word b C.history.length) : Mirror.Ready e C t hL hb u := by
  apply keep H hk _ anch count
  intro a ha
  apply fr
  rcases ha with h|h|h
  · exact h.1
  · unfold Start.address Start.right Mirror.head at h
    omega
  · unfold Mirror.table Start.scratch Start.address Start.right Mirror.head at h
    omega

end WMI.PivotCache.MirrorFrame

