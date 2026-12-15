import WMI.PivotLabels

/-!
# One numerical and physical GX pivot on the scalar Word-RAM

The caller gives the two physical slots, not the entering permanent
label. It is loaded from the current free-slot array. The cache then
appends a rank-one correction and the physical label arrays are
exchanged, refining the same `GX.Layout.swap` on both structures.
-/
namespace WMI.PivotCache.Move

open WMI.RAM

def Preserves (c : Cmd) (z : Reg) : Prop :=
  match c with
  | .skip => True
  | .op (.lit d _) | .op (.mov d _) | .op (.alu _ d _ _) | .op (.load d _) => z ≠ d
  | .op (.store _ _) => True
  | .seq c d | .branch _ c d => Preserves c z ∧ Preserves d z
  | .loop _ c => Preserves c z

theorem Preserves.value {b k : Nat} {s t : State b} {c : Cmd} {z : Reg}
    (h : Exec c s k t) (f : Preserves c z) : t.reg z = s.reg z := by
  induction h with
  | skip => rfl
  | @op _ op =>
    cases op <;> first | rfl | exact State.put_ne _ _ f
  | seq _ _ ih ig => exact (ig f.2).trans (ih f.1)
  | yes _ _ ih => exact ih f.1
  | no _ _ ih => exact ih f.2
  | stop _ => rfl
  | more _ _ _ ih ig => exact (ig f).trans (ih f)

instance (c : Cmd) (z : Reg) : Decidable (Preserves c z) :=
  match c with
  | .skip => isTrue trivial
  | .op (.lit d _) | .op (.mov d _) | .op (.alu _ d _ _) | .op (.load d _) => inferInstanceAs (Decidable (z ≠ d))
  | .op (.store _ _) => isTrue trivial
  | .seq c d | .branch _ c d =>
    @instDecidableAnd (Preserves c z) (Preserves d z) (instDecidablePreserves c z)
      (instDecidablePreserves d z)
  | .loop _ c => instDecidablePreserves c z

variable {F : Type} [Field F] {q b r n a u : Nat} {e : F ≃ Fin q}
variable {s t : State b} {C : Cache F r (r+n)} {L : Layout.Region}
variable {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r} {i : Fin r} {j : Fin n}

def select : List Op :=
  [.mov 78 103,.alu .add 96 102 104,.alu .add 96 100 96,.load 93 96]

def code : Cmd :=
  .seq (block select) (.seq Sweep.pivot (block Labels.exchange))

private theorem add (x y : Nat) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.add_mod]

omit [Field F] in
private theorem selection (g : Labels.Args s a u i j) (h : Labels.Image s a u z.labels) :
    let t := execute select s
    t.reg 78 = word b i.val ∧ t.reg 93 = word b (z.free j).val := by
  intro t
  refine ⟨g.leaving,?_⟩
  change s.mem (Bin.eval .add (s.reg 100) (Bin.eval .add (s.reg 102) (s.reg 104))) = _
  rw [g.labels,g.rows,g.entering,add,add]
  exact h.fwd (.inr j)

private theorem labels_frame (g : Labels.Image s a u z.labels) (h : Layout.Image e s L C)
    (hsep : L.inv+q ≤ a) (room : C.history.length < L.cap)
    (frame : Layout.Fresh s t L r (r+n) C.history.length) :
    Labels.Image t a u z.labels := by
  have u_lt (k : Fin r) : L.left k C.history.length < a := by
    have hh := Address.digit_lt k.isLt room
    unfold Address.digit at hh
    unfold Layout.Region.left
    obtain ⟨_,_,_,_,_,_,_⟩ := h.bound.chain
    have := h.bound.bc
    omega
  have v_lt (k : Fin (r+n)) : L.right k C.history.length < a := by
    have hh := Address.digit_lt k.isLt room
    unfold Address.digit at hh
    unfold Layout.Region.right
    obtain ⟨_,_,_,_,_,_,_⟩ := h.bound.chain
    have := h.bound.ca
    omega
  have a_m := g.bound.lo
  have u_m := g.bound.hi
  have dis (p : Nat) (hx : a ≤ p) (hf : p < 2^b) :
      t.mem (word b p) = s.mem (word b p) := by
    apply frame
    · intro k
      have := u_lt k
      exact Layout.addr_diff hf (by omega) (by omega)
    · intro k
      have := v_lt k
      exact Layout.addr_diff hf (by omega) (by omega)
  refine ⟨g.bound,fun x => ?_,fun x => ?_⟩
  · rw [dis]
    · exact g.fwd x
    · omega
    · have := Labels.slot_lt x
      omega
  · rw [dis]
    · exact g.inv x
    · omega
    · have := (z.labels x).isLt
      omega

private theorem cache_frame (g : Labels.Image s a u z.labels) (h : Layout.Image e s L C)
    (hsep : L.inv+q ≤ a)
    (frame : ∀ p : Word b, (∀ x : Fin r ⊕ Fin n, p ≠ word b (a+Labels.slot x)) →
        (∀ x : Fin (r+n), p ≠ word b (u+x.val)) → t.mem p = s.mem p) :
    Layout.Image e t L C := by
  have a_m := g.bound.lo
  have u_m := g.bound.hi
  obtain ⟨_,_,_,_,_,_,_⟩ := h.bound.chain
  have f (p : Nat) (hp : p < L.inv+q) : t.mem (word b p) = s.mem (word b p) := by
    apply frame
    · intro k
      have := Labels.slot_lt k
      exact Layout.addr_diff (by omega) (by omega) (by omega)
    · intro k
      have := k.isLt
      exact Layout.addr_diff (by omega) (by omega) (by omega)
  have index (x y : F) : q*(e x).val+(e y).val < q*q := by
    simpa [Address.digit,Nat.mul_comm (e x).val q] using Address.digit_lt (e x).isLt (e y).isLt
  refine ⟨h.bound,h.room,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    have hp := index x y; have := h.bound.ms
    rw [f _ (by unfold Word.address; omega)]
    exact h.mul x y
  · intro x y
    have hp := index x y; have := h.bound.am
    rw [f _ (by unfold Word.address; omega)]
    exact h.add x y
  · intro x y
    have hp := index x y; have := h.bound.si
    rw [f _ (by unfold Word.address; omega)]
    exact h.sub x y
  · intro x
    have := (e x).isLt
    rw [f _ (by omega)]
    exact h.inverse x
  · intro i j
    have := Address.digit_lt i.isLt j.isLt
    unfold Address.digit at this
    have := h.bound.ab
    rw [f _ (by unfold Layout.Region.base; omega)]
    exact h.base i j
  · intro i k
    have := k.isLt
    have := Address.digit_lt i.isLt (show k.val < L.cap by have := h.room; omega)
    unfold Address.digit at this
    have := h.bound.bc
    rw [f _ (by unfold Layout.Region.left; omega)]
    exact h.left i k
  · intro j k
    have := k.isLt
    have := Address.digit_lt j.isLt (show k.val < L.cap by have := h.room; omega)
    unfold Address.digit at this
    have := h.bound.ca
    rw [f _ (by unfold Layout.Region.right; omega)]
    exact h.right j k

theorem comove (g : Labels.Args s a u i j) (hj : Labels.Image s a u z.labels)
    (h : Layout.Image e s L C) (hA : C.eval = z.A)
    (hG : Sweep.Globals e ((s.put 78 (word b i.val)).put 93 (word b (z.free j).val))
      L C i (z.free j))
    (hsep : L.inv+q ≤ a) (hr : r < 2^b) (hn : r+n < 2^b)
    (room : C.history.length < L.cap) :
    ∃ t, Exec code s (Sweep.clocks r (r+n) C.history.length+15) t ∧
      Layout.Image e t L (C.push (C.prepare i (z.free j))) ∧
      (C.push (C.prepare i (z.free j))).eval = (z.swap i j).A ∧
      Labels.Image t a u (z.swap i j).labels := by
  let s' := execute select s
  obtain ⟨hrow,henter⟩ := selection g hj
  have ready : Sweep.Globals e s' L C i (z.free j) :=
    ⟨hG.cap,hG.cols,hG.ubase,hG.vbase,hG.base,hrow,hG.invPtr,hG.sub,hG.zero,hG.one,
      hG.active,hG.litone,hG.qsize,hG.mul,henter,hG.add,hG.rows⟩
  have num : Layout.Image e s' L C := h.congr rfl
  obtain ⟨v,hpivot,hnumeric,_,hf⟩ := Sweep.pivot_exec ready num hr hn room
  have hjs : Labels.Image s' a u z.labels := ⟨hj.bound,hj.fwd,hj.inv⟩
  have hjv := labels_frame hjs num hsep room hf
  have args : Labels.Args v a u i j := by
    constructor
    all_goals
      rw [Preserves.value hpivot (by decide)]
      first | exact g.labels | exact g.inverse | exact g.rows | exact g.leaving | exact g.entering
  obtain ⟨t,hstep,ht,_,hf'⟩ := Labels.exchange_exec args hjv
  refine ⟨t, ?_, cache_frame hjv hnumeric hsep hf', ?_, ht⟩
  · rw [show Sweep.clocks r (r+n) C.history.length+15 =
      4+(Sweep.clocks r (r+n) C.history.length+11) by omega]
    exact .seq (block_exec select _) (.seq hpivot hstep)
  · rw [C.push_eval,hA]
    rfl

theorem compiled (g : Labels.Args s a u i j) (hj : Labels.Image s a u z.labels)
    (h : Layout.Image e s L C) (hA : C.eval = z.A)
    (hG : Sweep.Globals e ((s.put 78 (word b i.val)).put 93 (word b (z.free j).val))
      L C i (z.free j))
    (hsep : L.inv+q ≤ a) (hr : r < 2^b) (hn : r+n < 2^b)
    (room : C.history.length < L.cap) (text : code.span < 2^b)
    {D : Matrix (Fin r) (Fin (r+n)) F} (hd : z.Represents D) (hnz : z.grid i j ≠ 0) :
    ∃ t, run (compile code) (Sweep.clocks r (r+n) C.history.length+16) (word b 0) s = some t ∧
      Layout.Image e t L (C.push (C.prepare i (z.free j))) ∧
      (C.push (C.prepare i (z.free j))).eval = (z.swap i j).A ∧
      Labels.Image t a u (z.swap i j).labels ∧
      (z.swap i j).Represents D ∧
      (z.swap i j).grid = WMI.GX.slotPivot false z.grid i j ∧
      (z.swap i j).grid.transpose = WMI.GX.slotPivot true z.grid.transpose j i := by
  obtain ⟨t,he,hu,hv,hw⟩ := comove g hj h hA hG hsep hr hn room
  exact ⟨t,he.run_compile text,hu,hv,hw,hd.swap hnz⟩

theorem scalar_ticks {r n : Nat} (h : r ≤ n) (hn : 0 < n) (k : Nat) :
    Sweep.clocks r (r+n) k+16 ≤ 126*n*(k+1) := by
  unfold Sweep.clocks
  have a : (15*k+37)*r ≤ (15*k+37)*n := Nat.mul_le_mul_left _ h
  have b : (15*k+24)*(r+n) ≤ (15*k+24)*(n+n) := Nat.mul_le_mul_left _ (by omega)
  have c : 15*k+41 ≤ (15*k+41)*n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (15*k+41) hn
  have d : (15*k+41)*n+(15*k+37)*n+(15*k+24)*(n+n) ≤ 126*n*(k+1) := by
    have : (15*k+41)*n+(15*k+37)*n+(15*k+24)*(n+n)+66*n*k = 126*n*(k+1) := by ring
    omega
  omega

end WMI.PivotCache.Move
