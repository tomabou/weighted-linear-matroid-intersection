import WMI.CostProfileResidualRoom

/-! The remaining native residual primitive need only write its right
matrix and the reusable work area. This wrapper computes every input/
output address, seals the right metadata pointer, and derives the
profile driver's exact callback contract and frame. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.TensorPrune.Order WMI.TensorPrune.Residual
variable {F : Type} [Field F] {b q H bits p0 i h src : ℕ}
variable {g : Layout} {s t : State b}

def CoreFrame (s t : State b) (g : Layout) (q H i h work : ℕ) :=
  ∀ z : Word b,
    (z.val < imageAt g q H (2*i+1) ∨ imageAt g q H (2*i+1)+height h*rowWords g q ≤ z.val) →
    (z.val < workAt g q H ∨ workAt g q H+work ≤ z.val) → t.mem z=s.mem z

def ResidualCore (e : F ≃ Fin q) (g : Layout) (_C : AnyAllocation e g b bits p0 H)
    (core : Cmd) (fee : ℕ → ℕ) (work : ℕ) :=
  ∀ {i h p d src W s} {M : Matrix (Fin (height h+height h)) (Fin g.columns) F}
    {S : Finset (Fin g.columns)},
    PlacedValid g b q p0 H i (h+1) p d src W →
    Header g s → Cursor s i (h+1) (p+1) (d+1) 1 → Addresses s g q H i h src →
    Resident e s g i src M →
    Plan h (top M) S → WMI.Cost.Merge.OrderedTape s (g.out (2*i)) S →
    ∃ (t : State b) (k : ℕ) (L : (Fin (height h) → F) →ₗ[F] (Fin (height h) → F)),
      Exec core s k t ∧ k≤fee h ∧ Header g t ∧
      (∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=s.reg z) ∧
      t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧ CoreFrame s t g q H i h work ∧
      (∀ j ∈ S, col (bottom M) j = L (col (top M) j)) ∧
      PackedMat e t g (imageAt g q H (2*i+1))
        (Matrix.of fun j x => lower (col (top M)) (col (bottom M)) L x j)

def sealCmd : Cmd := .op (.store 172 171)
def residualCmd (q : ℕ) (core : Cmd) : Cmd :=
  .seq (block (residualOps q)) (.seq core sealCmd)
def residualFee (fee : ℕ → ℕ) (h : ℕ) := fee h+22

theorem seal_exact {e : F ≃ Fin q} {p d work : ℕ} {W : Word b → Prop}
    (C : AnyAllocation e g b bits p0 H) (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (R : ResidualRoom g b q H work)
    (K : CoreFrame s t g q H i h work) (Hh : Header g t)
    (hp : t.reg 172=word b (g.ptr (2*i+1))) (hd : t.reg 171=word b (imageAt g q H (2*i+1))) :
    let v := (Op.store 172 171).exec t
    Exec sealCmd t 1 v ∧ Header g v ∧
      ResidualFrame s v g q H i h work ∧ v.mem (word b (g.ptr (2*i+1)))=word b (imageAt g q H (2*i+1)) ∧
      (∀ {M : Matrix (Fin (height h)) (Fin g.columns) F},
        PackedMat e t g (imageAt g q H (2*i+1)) M →
        PackedMat e v g (imageAt g q H (2*i+1)) M) := by
  let v := (Op.store 172 171).exec t
  have VM : v.mem=(t.write (word b (g.ptr (2*i+1))) (word b (imageAt g q H (2*i+1)))).mem := by
    change (t.write (t.reg 172) (t.reg 171)).mem=_
    rw [hp,hd]
  have cut := V.base.geom.childBound
  have hmeta := C.base.metaFit cut
  have hLo : g.ptr (2*i+1) < imageAt g q H (2*i+1) := by
    have hv := image_lo g q H (2*i+1)
    have hs := C.base.arena.sep
    have ht := C.base.maskAfter
    unfold residualBase at hv
    unfold Layout.ptr
    omega
  have Vbase := V.right C (show ResidualRoom g b q H 0 from ⟨by have := R.fit;omega⟩)
  have fringe : imageAt g q H (2*i+1)+height h*rowWords g q≤2^b :=
    Vbase.base.geom.srcFit.le
  refine ⟨.op,⟨Hh.metadata,Hh.tapes,Hh.slots,Hh.packets,Hh.lanes,Hh.width,Hh.mask,Hh.half⟩,?_,?_,?_⟩
  · intro a hN hR hW
    rw [VM,State.write_ne _ _ hN]
    exact K a hR hW
  · rw [VM,State.write_eq]
  · intro M hM
    apply hM.frame fringe
    intro a ha
    rw [VM,State.write_ne]
    intro he
    unfold matrixBand at ha
    rw [he,word_exact hmeta] at ha
    exact (not_le_of_gt hLo) ha.1

theorem placement_saved (q : ℕ) (z : Reg) (h : 179<z.val) :
    WMI.Packed.Rows.saves z (block (residualOps q)) = true := by
  have ne (a : Reg) (ha : a.val≤179) : z≠a := fun e => by rw [e] at h;omega
  simp [residualOps,block,WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,
    ne 160 (by decide),ne 170 (by decide),ne 171 (by decide),ne 172 (by decide),
    ne 173 (by decide),ne 174 (by decide),ne 175 (by decide),ne 176 (by decide),
    ne 177 (by decide),ne 178 (by decide),ne 179 (by decide)]

theorem residual_contract {e : F ≃ Fin q}
    (C : AnyAllocation e g b bits p0 H) (core : Cmd) (fee : ℕ → ℕ) (work : ℕ)
    (room : ResidualRoom g b q H work) (slots : g.slots=2^H+1)
    (paid : ResidualCore e g C core fee work) :
    ResidualContract e g (placedPolicy C) (residualCmd q core) (residualFee fee) := by
  intro i h p d src W s M S valid Hs As input plan tape
  let u := execute (residualOps q) s
  obtain ⟨launch,addr,cur,header,hm⟩ := residual_place C valid As Hs input.pointer slots
  have inputU : Resident e u g i src M :=
    input.frame valid.base.geom.srcFit.le (fun z _ => congrFun hm z)
  let tapeU := OrderedTape.keep_mem (v:=u) tape hm
  obtain ⟨t,k,L,run,hfee,htH,regs,r171,r172,Hframe,hL,hmat⟩ :=
    paid valid header cur addr inputU plan tapeU
  have Cframe : CoreFrame s t g q H i h work :=
    fun z hz hw => (Hframe z hz hw).trans (congrFun hm z)
  let v := (Op.store 172 171).exec t
  have ⟨tail,vH,fr,ptr,vm⟩ :=
    seal_exact C valid room Cframe htH (r172.trans addr.metaRight) (r171.trans addr.target)
  have keep : Keep W (p+1) s v := fr.keep C valid (fun z hz hz' =>
    (show v.reg z=t.reg z from rfl).trans ((regs z hz hz').trans (WMI.Packed.Rows.saved launch z (placement_saved q z (by omega)))))
  obtain ⟨tapeV⟩ := fr.leftTape C valid tape (Plan.size_le plan)
  have next := PlacedValid.right C valid (show ResidualRoom g b q H 0 from ⟨by have := room.fit;omega⟩)
  have out : Resident e v g (2*i+1) (imageAt g q H (2*i+1))
      (Matrix.of fun j x => lower (col (top M)) (col (bottom M)) L x j) :=
    ⟨ptr,vm hmat⟩
  exact ⟨v,_,_,L,tapeV,.seq launch (.seq run tail),by unfold residualFee;omega,vH,keep,hL,out,next⟩

end WMI.Cost.ProfileDriver

