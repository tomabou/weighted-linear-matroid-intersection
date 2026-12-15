import WMI.CostProfileAllocation

/-! Arbitrary finite-field encodings use the same actual mask kernel.
A q-word guard gap keeps the computed one-past zero-plane address
inside the model without imposing e(0)=0. The normalized bijection
below is used only to reuse the static geometry proof; no field word
is translated, and all native programs use the original e. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order WMI.TensorPrune.Input
variable {F : Type} [Field F] {b q bits p0 H i h p d src r n : ℕ} {g : Layout}
variable {W : Word b → Prop} {s : State b}

def normal (e : F ≃ Fin q) : F ≃ Fin q := e.trans (Equiv.swap (e 0) (e 0 - e 0))

theorem normal_zero (e : F ≃ Fin q) : (normal e 0).val=0 := by
  rw [normal,Equiv.trans_apply,Equiv.swap_apply_left]
  simp [Fin.sub_def]

structure AnyAllocation (e : F ≃ Fin q) (g : Layout) (b bits p0 H : ℕ) : Prop where
  base : Allocation (normal e) g b bits p0 H
  margin : p0+q≤g.mask

structure AnyValid (g : Layout) (b q p0 H i h p d src : ℕ) (W : Word b → Prop) : Prop where
  geom : Valid g b q p0 H i h p d src W
  endGuard : src+height h*rowWords g q+q<2^b

theorem AnyAllocation.scope {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H)
    (A : AnyValid g b q p0 H i h p d src W) :
    Scope e g b bits (2^H) (2*2^H) i h p d src W := by
  have G := C.base.scope A.geom
  refine ⟨G.room,G.positive,G.nodes,G.cell,G.size,G.metaTop,G.maskTop,G.tapeTop,G.srcFit,
    G.srcStack,G.srcMeta,G.watchStack,G.watchAlias,G.watchMerge,G.watchLeaf,?_⟩
  intro hz
  have old := G.leafRoom hz
  have hsrc := A.geom.srcBand
  have hEnd := A.endGuard
  have hBound := C.margin
  have hzero := (e 0).isLt
  rw [hz,height,Nat.one_mul,rowWords] at hsrc hEnd
  have M : WMI.Cost.Leaf.Mask.Room b (src+(e 0).val) g.mask g.columns g.packets q g.lanes := by
    refine ⟨?_,by omega,old.mask.output,old.mask.remain,old.mask.lane,old.mask.stride,old.mask.one⟩
    unfold WMI.Cost.Merge.Apart
    omega
  exact ⟨M,old.enough,old.pos,old.bits,old.half,old.cover,old.out⟩

theorem AnyAllocation.left {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H)
    (A : AnyValid g b q p0 H i (h+1) p d src W) :
    AnyValid g b q p0 H (2*i) h (p+1) (d+1) src (keepParent g q i src (height (h+1)) W) := by
  have hfit := A.endGuard
  simp only [height] at hfit
  rw [Nat.add_mul] at hfit
  exact ⟨C.base.left A.geom,by omega⟩

def AnyAllocation.policy {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H) :
    Policy e g b bits (2^H) (2*2^H) where
  valid := fun i h p d src W => AnyValid g b q p0 H i h p d src W
  arena := C.base.arena
  half := C.base.half
  cols := C.base.colsFit.le
  scope := C.scope
  left := C.left

theorem AnyAllocation.right {e : F ≃ Fin q} {dst : ℕ} (C : AnyAllocation e g b bits p0 H)
    (A : AnyValid g b q p0 H i (h+1) p d src W)
    (dstFit : dst+height h*rowWords g q+q<2^b) (dstLo : g.mask+g.packets≤dst) :
    C.policy.valid (2*i+1) h (p+1) (d+1) dst (keepLeft g i (height h) W) :=
  ⟨C.base.right A.geom (by omega) dstLo,dstFit⟩

theorem AnyAllocation.initial {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H)
    (fit : src+height H*rowWords g q=p0) :
    C.policy.valid 1 H p0 0 src (fun z => z.val<p0) := by
  have hU := C.base.maskFit
  have hM := C.margin
  exact ⟨C.base.initial fit,by omega⟩

def guardLayout (g : Layout) (q : ℕ) : Layout := {g with mask := g.mask+q}

def guardOps (q : ℕ) : List Op := [.lit 238 q,.alu .add 236 236 238]

theorem guard_exec (H : Header g s) :
    let t := execute (guardOps q) s
    Exec (block (guardOps q)) s 2 t ∧ Header (guardLayout g q) t ∧ t.mem=s.mem ∧
      ∀ a : Reg, a≠236 → a≠238 → t.reg a=s.reg a := by
  let t := execute (guardOps q) s
  refine ⟨block_exec _ _,⟨H.metadata,H.tapes,H.slots,H.packets,H.lanes,H.width,?_,H.half⟩,rfl,?_⟩
  · change Bin.eval .add (s.reg 236) (word b q) = _
    rw [H.mask,wAdd];rfl
  · intro a ha hb
    simp [guardOps,Op.exec,ha,hb]

theorem parts_enough (n L : ℕ) (hl : 0 < L) : n≤Rows.parts n L*L := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      simp
    · rw [Rows.parts_step (by omega) hl,Nat.add_mul,Nat.one_mul]
      by_cases hc : n≤L
      · rw [min_eq_left hc,Nat.sub_self,Rows.parts_zero hl]
        simpa using hc
      · rw [min_eq_right (by omega)]
        have hd := ih (n-L) (by omega)
        omega

theorem guard_allocation (e : F ≃ Fin q) (v : Geometry)
    (hL : 0 < v.lanes) (hhL : v.lanes≤b) (hN : n<2^b)
    (hw : 1<b) (hh : 2^bits<b) (hh₂ : b≤2^bits*2)
    (hF : Boot.finish v q n (2^H) H+q<2^b) :
    let g := guardLayout (Boot.layout v q n (2^H) H (2^bits)) q
    AnyAllocation e g b bits (Boot.stack v q n (2^H)) H := by
  let old := Boot.layout v q n (2^H) H (2^bits)
  let g := guardLayout old q
  have oldFit : Boot.finish v q n (2^H) H<2^b := by omega
  have oldA := Boot.arena (j:=2^bits) v oldFit
  have hm : old.tapes+2*2^H*old.slots=old.mask := rfl
  have hG : g.mask+g.packets<2^b := by
    change old.mask+q+packets v n<2^b
    change old.mask+packets v n+q<2^b at hF
    omega
  have AA : Arena g b (2^H) (2*2^H) := ⟨oldA.pitch,oldA.ptrFit,oldA.outFit,oldA.sep⟩
  refine ⟨⟨AA,rfl,?_,hG,parts_enough n v.lanes hL,hN,hw,rfl,hh,hh₂,hL,hhL,normal_zero e⟩,?_⟩
  · change old.tapes+2*2^H*old.slots≤old.mask+q
    omega
  · change Boot.stack v q n (2^H)+q ≤ old.mask+q
    have h : Boot.stack v q n (2^H)≤old.metadata := by
      change Boot.stack v q n (2^H)≤Boot.stack v q n (2^H)+H
      omega
    have ht : old.metadata+2*2^H≤old.tapes := oldA.sep
    omega

end WMI.Cost.ProfileDriver

