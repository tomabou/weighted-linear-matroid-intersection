import WMI.CostProfileResidualArena

namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed.Walk WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q H i h p d p0 src bits m : ℕ}
variable {s t : State b} {g : Layout} {W : Word b → Prop}

def residualOps (q : ℕ) : List Op :=
  [.lit 160 q,.alu .mul 177 233 160,.alu .sub 178 232 226,
   .alu .mul 179 178 177,.alu .add 179 179 160,.alu .add 170 236 233,
   .alu .shl 171 220 226,.alu .add 171 171 226,.alu .add 172 230 171,
   .alu .mul 171 171 179,.alu .add 171 170 171,
   .alu .add 173 178 178,.alu .mul 173 173 179,.alu .add 173 170 173,
   .alu .add 174 230 220,.load 174 174,
   .alu .shl 175 220 226,.alu .mul 175 175 232,.alu .add 175 231 175,
   .alu .sub 176 221 226,.alu .shl 176 226 176]

structure Addresses (s : State b) (g : Layout) (q H i h src : ℕ) : Prop where
  target : s.reg 171 = word b (imageAt g q H (2*i+1))
  metaRight : s.reg 172 = word b (g.ptr (2*i+1))
  work : s.reg 173 = word b (workAt g q H)
  source : s.reg 174 = word b src
  leftTape : s.reg 175 = word b (g.out (2*i))
  height : s.reg 176 = word b (2^h)
  rowPitch : s.reg 177 = word b (rowWords g q)
  imagePitch : s.reg 179 = word b (imagePitch g q H)

private theorem shl2 {x : ℕ} (hw : 1<b) (hx : x<2^b) :
    Bin.eval .shl (word b x) (word b 1) = word b (2*x) := by
  rw [Bin.eval,word_exact hx,word_exact (Nat.one_lt_two_pow (by omega)),
    ite_eq_left hw,Nat.shiftLeft_eq]
  simp [Nat.mul_comm]

theorem residual_place {e : F ≃ Fin q}
    (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W) (A : Cursor s i (h+1) (p+1) (d+1) 1)
    (HeaderS : Header g s) (hs : s.mem (word b (g.ptr i))=word b src)
    (slot : g.slots=2^H+1) :
    let u := execute (residualOps q) s
    Exec (block (residualOps q)) s 21 u ∧
      Addresses u g q H i h src ∧ Cursor u i (h+1) (p+1) (d+1) 1 ∧
      Header g u ∧ u.mem=s.mem := by
  let u := execute (residualOps q) s
  have G := C.scope V.base
  have hS : 2^H+1<2^b := by
    have hf := C.base.arena.outFit
    have nZ : 0<2*2^H := Nat.mul_pos (by decide) (Nat.two_pow_pos H)
    have hp := Nat.le_mul_of_pos_left g.slots nZ
    rw [←slot]
    omega
  have hhalf : h<b := by
    have hT : (i+1)*2^(h+1)≤2^b := G.room.tree
    have pp : 0<2^h := Nat.two_pow_pos h
    have hMul := Nat.le_mul_of_pos_left (2^(h+1)) (show 0 < i+1 by omega)
    rw [Nat.pow_succ] at hMul hT
    by_contra! e
    have := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) e
    omega
  have hrow : u.reg 177 = word b (rowWords g q) := by
    change Bin.eval .mul (s.reg 233) (word b q) = _
    rw [HeaderS.packets,wMul];rfl
  have hz : u.reg 178 = word b (2^H) := by
    change Bin.eval .sub (s.reg 232) (s.reg 226) = _
    rw [HeaderS.slots,A.one,slot,wSub hS (Nat.le_add_left 1 (2^H))];rfl
  have hi : u.reg 179 = word b (imagePitch g q H) := by
    change Bin.eval .add (Bin.eval .mul (u.reg 178) (u.reg 177)) (word b q) = _
    rw [hrow,hz,wMul,wAdd];rfl
  have base : u.reg 170=word b (residualBase g) := by
    change Bin.eval .add (s.reg 236) (s.reg 233) = _
    rw [HeaderS.mask,HeaderS.packets,wAdd];rfl
  have next : Bin.eval .add (Bin.eval .shl (s.reg 220) (s.reg 226)) (s.reg 226) = word b (2*i+1) := by
    rw [A.node,A.one,shl2 G.room.word G.room.node_lt,wAdd]
  refine ⟨block_exec _ _,⟨?_,?_,?_,?_,?_,?_,hrow,hi⟩,
    ⟨A.node,A.rank,A.top,A.depth,A.run,A.mode,A.one⟩,
    ⟨HeaderS.metadata,HeaderS.tapes,HeaderS.slots,HeaderS.packets,HeaderS.lanes,HeaderS.width,
      HeaderS.mask,HeaderS.half⟩,rfl⟩
  · change Bin.eval .add (u.reg 170) (Bin.eval .mul
      (Bin.eval .add (Bin.eval .shl (s.reg 220) (s.reg 226)) (s.reg 226)) (u.reg 179)) = _
    rw [base,next,hi,wMul,wAdd];rfl
  · change Bin.eval .add (s.reg 230) (Bin.eval .add
      (Bin.eval .shl (s.reg 220) (s.reg 226)) (s.reg 226)) = _
    rw [HeaderS.metadata,next,wAdd];rfl
  · change Bin.eval .add (u.reg 170) (Bin.eval .mul
      (Bin.eval .add (u.reg 178) (u.reg 178)) (u.reg 179)) = _
    rw [base,hz,hi,wAdd,wMul,wAdd,←Nat.two_mul];rfl
  · change s.mem (Bin.eval .add (s.reg 230) (s.reg 220)) = _
    rw [HeaderS.metadata,A.node,wAdd]
    exact hs
  · change Bin.eval .add (s.reg 231) (Bin.eval .mul
      (Bin.eval .shl (s.reg 220) (s.reg 226)) (s.reg 232)) = _
    rw [HeaderS.tapes,A.node,A.one,HeaderS.slots,shl2 G.room.word G.room.node_lt,wMul,wAdd]
    rfl
  · change Bin.eval .shl (s.reg 226) (Bin.eval .sub (s.reg 221) (s.reg 226)) = _
    rw [A.one,A.rank,wSub G.room.height (c:=1) (by omega),show h+1-1=h by omega]
    have h1 : 1<2^b := Nat.one_lt_two_pow (by have := G.room.word;omega)
    rw [Bin.eval,word_exact (hhalf.trans Nat.lt_two_pow_self),word_exact h1,
      ite_eq_left hhalf,Nat.one_shiftLeft]

def ResidualFrame (s t : State b) (g : Layout) (q H i h work : ℕ) :=
  ∀ z : Word b, z ≠ word b (g.ptr (2*i+1)) →
    (z.val < imageAt g q H (2*i+1) ∨ imageAt g q H (2*i+1)+height h*rowWords g q ≤ z.val) →
    (z.val < workAt g q H ∨ workAt g q H+work ≤ z.val) → t.mem z=s.mem z

theorem ResidualFrame.keep {e : F ≃ Fin q} {work : ℕ} (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (regs : ∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=s.reg z)
    (frame : ResidualFrame s t g q H i h work) : Keep W (p+1) s t := by
  have rg := V.base.geom
  have pp := rg.stack
  have Ph := rg.totalDepth
  have hm := C.base.stack
  have ht := C.base.arena.sep
  have hsk := C.base.maskAfter
  have hLow : p+1≤g.metadata := by omega
  have hmeta : g.ptr (2*i+1)<2^b := C.base.metaFit rg.childBound
  have htgt := image_lo g q H (2*i+1)
  have hwork : imageAt g q H (2*i+1)≤workAt g q H := image_mono g q H rg.childBound.le
  refine ⟨regs,?_,?_⟩
  · intro z hz
    apply frame z
    · intro he
      rw [he,word_exact hmeta] at hz
      unfold Layout.ptr at hz
      omega
    · exact .inl (by unfold residualBase at htgt;omega)
    · exact .inl (by unfold residualBase at htgt;omega)
  · intro z hz
    apply frame z
    · intro he
      have hd : Below i (h+1) (2*i+1) := (Below.self (2*i+1) h).right
      exact rg.metaWatch _ hd (by have := rg.positive;omega) (he ▸ hz)
    · exact .inl (V.watches.before (by omega) z hz)
    · exact .inl ((V.watches.before (by omega) z hz).trans_le hwork)

theorem ResidualFrame.leftTape {e : F ≃ Fin q} {Y : Finset (Fin g.columns)} {work : ℕ}
    (C : AnyAllocation e g b bits p0 H) (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (T : WMI.Cost.Merge.OrderedTape s (g.out (2*i)) Y) (small : Y.card≤height h)
    (frame : ResidualFrame s t g q H i h work) :
    Nonempty (WMI.Cost.Merge.OrderedTape t (g.out (2*i)) Y) := by
  have rg := V.base.geom
  have cap := rg.childBound
  have h₁ : height h≤2^H := by
    have := rg.totalDepth
    rw [height_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have roomy : g.out (2*i)+height h+1<2^b := by
    have := C.base.arena.out_room (i:=2*i) (by omega) h₁
    omega
  refine ⟨OrderedTape.frameBand T small roomy (fun z hz => ?_)⟩
  have hmeta := C.base.metaFit cap
  have hL := C.base.tapeLo (2*i)
  have hU := C.base.tapeHi (j:=2*i) (show 2*i<2*2^H by omega)
  have htgt := image_lo g q H (2*i+1)
  have hwork : imageAt g q H (2*i+1)≤workAt g q H := image_mono g q H cap.le
  unfold tapeBand at hz
  apply frame z
  · intro he
    rw [he,word_exact hmeta] at hz
    unfold Layout.ptr at hz
    omega
  · exact .inl (by unfold residualBase at htgt;omega)
  · exact .inl (by unfold residualBase at htgt;omega)

end WMI.Cost.ProfileDriver

