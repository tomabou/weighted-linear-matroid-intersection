import WMI.PivotPanelInterface

namespace WMI.PivotCache.PanelCallback
open WMI.RAM WMI.Contract WMI.Packed WMI.PivotCache.PanelHeader WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q r n addr scratch cols packets L ds done : ℕ}
    {pL sL pR sR u k : ℕ} {s t : State b} {enc : F ≃ Fin q} {C : Cache F r n}
    {off : Word b}

theorem right_slice (C : Cache F r n) (done L cols : ℕ) (lane : Fin b) :
    Gather.rightOperand C done L cols lane =
      MatrixTape.slice cols C.right (done*L) L lane := by
  ext k j
  let cell : ℕ → F := fun z => if h : z<n then C.right k ⟨z,h⟩ else 0
  change cell (Gather.packetIndex done L j.val lane.val) =
    cell (MatrixTape.column (done*L) L j lane)
  rw [Gather.packetIndex,Nat.add_mul,MatrixTape.column]

theorem Source.window (src : Source enc C s L packets pL sL pR sR)
    (hd : done+cols ≤ packets) (i : Fin C.history.length) (j : Fin cols)
    (lane : Fin b) (hl : lane.val < L) :
    Enc (Image.codec enc) s (word b (pR+done*q+i.val*sR+j.val*q)) lane
      (Gather.rightOperand C done L cols lane i j) := by
  let y : Fin packets := ⟨done+j.val,by omega⟩
  have hr := src.right i y lane hl
  rw [show pR+done*q+i.val*sR+j.val*q = pR+i.val*sR+y.val*q by unfold y; simp; ring]
  have eq : Gather.rightOperand C 0 L packets lane i y =
      Gather.rightOperand C done L cols lane i j := by
    let cell : ℕ → F := fun z => if h : z<n then C.right i ⟨z,h⟩ else 0
    change cell (Gather.packetIndex 0 L y.val lane.val) =
      cell (Gather.packetIndex done L j.val lane.val)
    simp [Gather.packetIndex,y]
  exact eq ▸ hr

private theorem row_le {i rows step len : ℕ} (hi : i < rows) (hlen : len ≤ step) :
    i*step+len ≤ rows*step := by
  have h := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

theorem geometry (R : Room q r k packets pL sL pR sR addr ds scratch off.val)
    (hq : 0 < q) (hd : done+cols ≤ packets) (hc : 0 < cols)
    (fit : off.val+bank r k cols*q ≤ 2^b) :
    Gather.Room b pL (off.val+0*q) sL (k*q) r (k*q) ∧
    Gather.Room b (pR+done*q) (off.val+r*k*q) sR (cols*q) k (cols*q) ∧
    Gather.Separated (off.val+0*q) (k*q) r (k*q)
      (pR+done*q) (off.val+r*k*q) sR (cols*q) k (cols*q) := by
  obtain ⟨hr,hL,hR,hds,ha,hb,ht,ho⟩ := R
  have hfit := off.isLt
  have hm := Nat.mul_le_mul_right q hd
  rw [Nat.add_mul] at hm
  have hp : 0 < packets*q := Nat.mul_pos (by omega) hq
  have hrow : r ≤ r*ds := by simpa using Nat.mul_le_mul_left r (show 1 ≤ ds by omega)
  have hcol : k ≤ k*sR := by simpa using Nat.mul_le_mul_left k (show 1 ≤ sR by omega)
  have hl : sL ≤ r*sL := by simpa using Nat.mul_le_mul_right sL hr
  have E : off.val+r*(k*q)+k*(cols*q) ≤ 2^b := by
    rw [PanelHeader.bank,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc k cols,
      ← Nat.add_assoc] at fit
    exact fit
  have left (i : ℕ) (hi : i < r) : pL+i*sL+k*q ≤ off.val := by
    have := row_le hi hL
    omega
  have right (i : ℕ) (hi : i < k) : pR+done*q+i*sR+cols*q ≤ off.val := by
    have := row_le hi (show done*q+cols*q ≤ sR by omega)
    omega
  simp only [Nat.zero_mul,Nat.add_zero,Nat.mul_assoc r k q]
  refine ⟨⟨fun i hi => (left i hi).trans hfit.le,?_,by omega,by omega,hL,le_rfl,?_⟩,
    ⟨fun i hi => (right i hi).trans hfit.le,?_,by omega,by omega,by omega,le_rfl,?_⟩,?_⟩
  · intro i hi
    have := row_le hi (le_refl (k*q))
    omega
  · intro i hi j _
    exact Or.inl ((left i hi).trans (Nat.le_add_right _ _))
  · intro i hi
    have := row_le hi (le_refl (cols*q))
    omega
  · intro i hi j _
    left
    have := right i hi
    omega
  · intro i hi j hj
    have := row_le hi (le_refl (k*q))
    have := right j hj
    exact ⟨Or.inr (by omega),Or.inl (by omega)⟩

def code (q : ℕ) (panel : Cmd) : Cmd :=
  .seq PanelHeader.code (.seq (GatherReady.code q) panel)

theorem ready {g : ℕ} {shape : ℕ → ℕ → ℕ → ℕ → Prop} {α : ℝ}
    (H : PanelKernel.Family enc g shape α) : Family enc g shape α := by
  obtain ⟨panel,c,space,time,hc,ht,hs,run⟩ := H
  let cmd := code q panel
  let D := space+g+q
  let cw := c+RankOne.factor q D (compile cmd)
  have hh : High cmd := fun z hz he => (Bool.and_eq_true _ _).mpr ⟨PanelHeader.saves z hz,
    (Bool.and_eq_true _ _).mpr ⟨GatherReady.saves q z hz,hs z (by omega) he⟩⟩
  refine ⟨cmd,cw,D,time,by unfold cw; omega,ht,hh,?_⟩
  intro N b u r n cols C hb hu hu' hbank hshape
  obtain ⟨hLegal,_,hbig⟩ := RankOne.enough q D N (compile cmd)
  have hw : wordBits (RankOne.factor q D (compile cmd)) N ≤ b :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hb
  have hw' : wordBits c N ≤ b := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hb
  have legal := DriveWidth.legal_up hw hLegal
  have fit := hbig.trans_le (Nat.pow_le_pow_right (by decide) hw)
  refine ⟨legal,?_⟩
  intro s off L packets pL sL pR sR addr ds done scratch hoff hL hL' hpack hcols hc' R P hp hwid B S
  have hq : 0 < q := Nat.zero_lt_of_lt (enc 0).isLt
  let K := C.history.length
  have hqq : q ≤ (N+2)^q := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hd : bank r K cols*q ≤ (N+2)^D := (Nat.mul_le_mul hbank hqq).trans (by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by unfold D; omega))
  have hs₀ : (N+2)^space ≤ (N+2)^D := Nat.pow_le_pow_right (by omega) (by unfold D; omega)
  have hroom : off.val+bank r K cols*q ≤ 2^b := by
    have ho := hoff.trans (Nat.pow_le_pow_right (by omega) (show g ≤ D by unfold D; omega))
    have two : (N+2)^D+(N+2)^D ≤ (N+2)^(D+1) := by
      rw [← Nat.mul_two,Nat.pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    exact ((Nat.add_le_add ho hd).trans two).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans fit.le)
  obtain ⟨RA,RB,sep⟩ := geometry R hq hcols hc' hroom
  let v := execute PanelHeader.ops s
  obtain ⟨ev,va,vp,vm,_⟩ := PanelHeader.exec P hp hwid
  have source : Source enc C v L packets pL sL pR sR := ⟨S.left,S.right⟩
  obtain ⟨t,et,A,patch,input,_,f⟩ := GatherReady.exec va vp RA RB sep source.left
    (source.window hcols)
  have G : Load.Outside s t off.val ((N+2)^D) := by
    intro x hx
    have cap : off.val+r*(K*q)+K*(cols*q) ≤ off.val+(N+2)^D := by
      rw [Nat.add_assoc,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.add_mul]
      exact Nat.add_le_add_left hd _
    change off.val+r*(C.history.length*q)+C.history.length*(cols*q) ≤ _ at cap
    rw [f x (by simp only [Nat.zero_mul,Nat.add_zero]; omega)
      (by rw [Nat.mul_assoc]; omega),vm]
  have hdq := Nat.mul_le_mul_right q hcols
  rw [Nat.add_mul] at hdq
  have hs₁ := R.dstFit
  have hs₂ := R.scratchFit
  have hs₃ := R.dstStride
  have Bt := PanelKernel.baseline hpack R.dstStride (by omega) off.isLt.le B G
  have P' : PanelKernel.Patch t (addr+done*q) scratch r cols ds :=
    ⟨patch.dst,patch.stride,patch.rows,patch.width,patch.scratch,patch.one⟩
  obtain ⟨t',k,e',_,hcost,hf,B'⟩ :=
    (run N b u (bank r K cols) 0 (r*K) r n cols C hw' hu hu' hbank
      (by unfold bank K; omega) (le_refl _) hshape).2
      t off L packets addr ds done scratch hoff hL hL' hpack R.dstStride hcols
      (by omega) hs₂ A P' Bt (fun l hl => (input l hl).1) (fun l hl => by
        rw [← right_slice]
        exact (input l hl).2)
  have e : Exec cmd s (12+(GatherReady.ticks q r C.history.length cols+k)) t' :=
    .seq ev (.seq et e')
  have hspan := legal.1
  rw [compile_length] at hspan
  refine ⟨t',_,e,e.run_compile (by omega),?_,?_,B'⟩
  · unfold price
    omega
  · intro x hx hx' hx''
    rw [hf x hx hx' (by omega),G x hx'']

theorem accelerated (enc : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0 < η) :
    Family enc g (fun u p l w => p≤u ∧ l≤Nat.sqrt (u-1)+1 ∧ w≤u) (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1/(4*(C:ℝ)) < η/4 ∧
      Family enc g (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) (1+(C:ℝ)+η/2) := by
  obtain ⟨thin,C,hC,hn,wide⟩ := PanelKernel.accelerated enc g hη
  exact ⟨ready thin,C,hC,hn,ready wide⟩

end WMI.PivotCache.PanelCallback
