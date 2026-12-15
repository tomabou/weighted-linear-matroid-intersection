import WMI.TensorResidualGather
import WMI.TensorAugmentBridge
import WMI.TensorInversePins

/-! Native positive-node precursor to packed Schur update:
counted left tape -> skinny block -> selected minor -> exact inverse.
The only input position list is the already returned left-child tape. -/
namespace WMI.TensorPrune.ResidualInverse
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge WMI.Cost.ProfileDriver
open WMI.TensorPrune.Order WMI.TensorPrune.GatherSetup WMI.TensorPrune.AugmentBridge
variable {F : Type} [Field F] [DecidableEq F] {b q H i h src : ℕ} {g : Layout} {s : State b}

def code (e : F ≃ Fin q) : Cmd :=
  .seq (ResidualGather.code q) (.seq (command e) (GaussControl.inverseCode e))

theorem exec (e : F ≃ Fin q)
    (a : Addresses s g q H i h src) (hdr : Header g s)
    {M : Matrix (Fin (2 * 2^h)) (Fin g.columns) F} (P : PackedMat e s g src M)
    {S : Finset (Fin g.columns)} (T : OrderedTape s (g.out (2*i)) S)
    {U : Matrix (Fin (2^h)) (Fin g.columns) F}
    (htop : ∀ (r : Fin (2^h)) j, U r j = M (Fin.castLE (by omega) r) j)
    (ind : LinearIndepOn F U.col (S : Set (Fin g.columns)))
    (Rg : GatherBlock.Room b src (sourceAt (workAt g q H) T.indices.length)
      (workAt g q H) (2 * 2^h) T.indices.length (rowWords g q))
    (Ridx : IndexPairs.Room b (g.out (2*i)+1) (workAt g q H) T.indices.length)
    (noOverlap : Apart src ((2 * 2^h)*rowWords g q) (workAt g q H) (2*T.indices.length))
    (hTape : g.out (2*i)+1+T.indices.length≤workAt g q H)
    (lane : 0<g.lanes) (wordLane : g.lanes≤b) (cover : g.columns≤g.packets*g.lanes)
    (colFit : g.columns≤2^b)
    (R : SelectLoop.Room b q T.indices.length (geo q (workAt g q H) (2^h) T.indices.length) (2^h))
    (Rinv : GaussControl.Room b q T.indices.length
      (augmentedAt q (workAt g q H) (2^h) T.indices.length)
      (augmentedAt q (workAt g q H) (2^h) T.indices.length+T.indices.length*(2*T.indices.length))
      (geo q (workAt g q H) (2^h) T.indices.length).times
      (geo q (workAt g q H) (2^h) T.indices.length).minus
      (geo q (workAt g q H) (2^h) T.indices.length).inv) :
    ∃ (t : State b) (k : ℕ) (p : Fin T.indices.length → Fin (2^h))
      (J : Gauss.Square F T.indices.length),
      Exec (code e) s k t ∧
      k≤((15+7*q)*T.indices.length+11)*(2*2^h)+(17*b+16)*T.indices.length+
        bound q (2^h) T.indices.length+GaussControl.bill T.indices.length*T.indices.length+53 ∧
      Function.Injective p ∧
      Augment.Tape t (outputAt (workAt g q H) (2^h) T.indices.length) p ∧
      GaussImage.Holds e t (augmentedAt q (workAt g q H) (2^h) T.indices.length) 1 J ∧
      J*((U.submatrix id (GatherBridge.selection T)).submatrix p id)=1 ∧
      SelectLoop.Read e t (geo q (workAt g q H) (2^h) T.indices.length)
        (M.submatrix id (GatherBridge.selection T)).row ∧
      Pointers t q (workAt g q H) (2^h) T.indices.length ∧
      ROM e t (workAt g q H) (2^h) T.indices.length ∧
      t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧ Header g t ∧
      (∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=s.reg z) ∧
      Frame s t (workAt g q H)
        (augmentedAt q (workAt g q H) (2^h) T.indices.length+
          T.indices.length*(2*T.indices.length)+2*T.indices.length-workAt g q H) := by
  let c := T.indices.length
  let w := workAt g q H
  let m := 2^h
  let geo' := geo q w m c
  let aug := augmentedAt q w m c
  let Mu := U.submatrix id (GatherBridge.selection T)
  have hMu : LinearIndependent F Mu.col := GatherBridge.selection_indep T U ind
  obtain ⟨u,k₁,he₁,hk₁,hHdr,hAddr,hCtrl,hRead,hF₁⟩ :=
    ResidualGather.exec e a hdr P T Rg Ridx noOverlap lane wordLane cover colFit
  have hEnd : aug+c*(2*c)+2*c≤2^b := Rinv.tmpFit
  have wSrc : w≤sourceAt w c := Nat.le_add_right _ _
  have srcSc : sourceAt w c≤scratchAt w m c := Nat.le_add_right _ _
  have scP : scratchAt w m c≤pivotAt w m c := Nat.le_add_right _ _
  have pI : pivotAt w m c ≤ indexAt w m c := Nat.le_add_right _ _
  have iO : indexAt w m c≤outputAt w m c := Nat.le_add_right _ _
  have oR : outputAt w m c≤romAt w m c := Nat.le_add_right _ _
  have scRom := scP.trans (pI.trans (iO.trans oR))
  have wRom := wSrc.trans (srcSc.trans scRom)
  have spanPos : 1≤2*WMI.PivotCache.FieldInit.span q := by
    have hq := (e 0).isLt
    unfold WMI.PivotCache.FieldInit.span
    omega
  have hw' : w+1≤aug := Nat.add_le_add wRom spanPos
  have hTapeFit : g.out (2*i)+1+c<2^b := by
    have hT' : g.out (2*i)+1+c≤w := hTape
    omega
  have Tc : Counted u (g.out (2*i)) T.indices := by
    refine ⟨?_,T.counted.2.frame hF₁ hTapeFit (Or.inl hTape)⟩
    rw [hF₁ _ (.inl (by rw [word_exact (by omega)]; omega))]
    exact T.counted.1
  have hTop : SelectLoop.Read e u geo' Mu.row := by
    intro r
    let r' : Fin (2*2^h) := r.castLE (by omega)
    have H := hRead r'
    have eq : (M.submatrix id (GatherBridge.selection T)).row r'=Mu.row r := by
      funext j
      exact (htop r (GatherBridge.selection T j)).symm
    rwa [eq] at H
  obtain ⟨v,k₂,p,he₂,hk₂,hp,hpT,hK,hGood,ptr,rom,h171,h172,hiV,hF₂⟩ :=
    AugmentBridge.exec e Mu hMu hAddr.work hAddr.leftTape hAddr.height Tc R ((Nat.le_add_right _ _).trans hEnd) hTop
  obtain ⟨t,k₃,J,he₃,hk₃,hJ,hInv,hF₃,h162,h163,ht171,ht172,h174,h175,h188,htH⟩ :=
    GaussControl.inverse_exec e ptr.matrix ptr.width ptr.mul ptr.sub ptr.inv hK hGood.det
      Rinv rom.mul rom.sub rom.inv
  change Frame u v (scratchAt w m c) (aug+c*(2*c)-scratchAt w m c) at hF₂
  change Row.Frame v t aug (c*(2*c)+2*c) at hF₃
  change Frame s u w (2*c+(2*m)*c) at hF₁
  have augGap : outputAt w m c+c≤aug := by
    simp only [aug,augmentedAt,romAt]
    have h := R.capFit
    have hc : c≤m := by
      have hh := LinearIndependent.fintype_card_le_finrank hMu
      simpa using hh
    omega
  have newTape : Augment.Tape t (outputAt w m c) p := by
    intro j
    have hj := j.isLt
    rw [hF₃ _ (.inl (by rw [word_exact (by omega)]; omega))]
    exact hpT j
  have scratchGap : geo'.source+(2*m)*c≤scratchAt w m c := le_rfl
  have gaps : w≤scratchAt w m c ∧ scratchAt w m c≤aug :=
    ⟨wSrc.trans srcSc,scRom.trans (Nat.le_add_right _ _)⟩
  have newRead : SelectLoop.Read e t geo' (M.submatrix id (GatherBridge.selection T)).row := by
    intro r
    apply ElimRAM.cells_frame e _ (hRead r)
    intro j hj
    rw [List.length_ofFn] at hj
    have hh := Nat.mul_le_mul_right c (show r.val+1≤2*m from r.isLt)
    rw [Nat.succ_mul] at hh
    have hz : geo'.source+r.val*c+j<scratchAt w m c := by omega
    change t.mem (word b (geo'.source+r.val*c+j)) = u.mem (word b (geo'.source+r.val*c+j))
    rw [hF₃ _ (.inl (by rw [word_exact (by omega)];omega)),
      hF₂ _ (.inl (by rw [word_exact (by omega)];omega))]
  have hdrV : Header g v := by
    constructor <;> first
    | exact (hiV _ (by decide) (by decide)).trans hHdr.metadata
    | exact (hiV _ (by decide) (by decide)).trans hHdr.tapes
    | exact (hiV _ (by decide) (by decide)).trans hHdr.slots
    | exact (hiV _ (by decide) (by decide)).trans hHdr.packets
    | exact (hiV _ (by decide) (by decide)).trans hHdr.lanes
    | exact (hiV _ (by decide) (by decide)).trans hHdr.width
    | exact (hiV _ (by decide) (by decide)).trans hHdr.mask
    | exact (hiV _ (by decide) (by decide)).trans hHdr.half
  have hdrT : Header g t := by
    constructor <;> first
    | exact (htH _ (by decide) (by decide)).trans hdrV.metadata
    | exact (htH _ (by decide) (by decide)).trans hdrV.tapes
    | exact (htH _ (by decide) (by decide)).trans hdrV.slots
    | exact (htH _ (by decide) (by decide)).trans hdrV.packets
    | exact (htH _ (by decide) (by decide)).trans hdrV.lanes
    | exact (htH _ (by decide) (by decide)).trans hdrV.width
    | exact (htH _ (by decide) (by decide)).trans hdrV.mask
    | exact (htH _ (by decide) (by decide)).trans hdrV.half
  have ht238 := Rows.saved he₃ 238 (GaussControl.inverse_saves e (by decide) (by decide) (by decide))
  have ht239 := Rows.saved he₃ 239 (GaussControl.inverse_saves e (by decide) (by decide) (by decide))
  have Ptr : Pointers t q w m c := ⟨h162.trans ptr.matrix,h174.trans ptr.mul,h175.trans ptr.sub,
    h188.trans ptr.inv,h163.trans ptr.width,ht238.trans ptr.work,ht239.trans ptr.height⟩
  have Rom : ROM e t w m c := rom.frame ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hEnd)) (fun a _ ha => hF₃ a (.inl ha))
  refine ⟨t,_,p,J,.seq he₁ (.seq he₂ he₃),by omega,hp,newTape,hJ,hInv,newRead,Ptr,Rom,
    ht171.trans (h171.trans (hAddr.target.trans a.target.symm)),
    ht172.trans (h172.trans (hAddr.metaRight.trans a.metaRight.symm)),hdrT,?_,?_⟩
  · intro z h₁ h₂
    exact (htH z h₁ (by omega)).trans ((hiV z h₁ (by omega)).trans (hCtrl z h₁ h₂))
  · intro z hz
    change z.val<w ∨ w+(aug+c*(2*c)+2*c-w)≤z.val at hz
    have hsz : w+(2*c+(2*m)*c)≤scratchAt w m c := by
      unfold scratchAt sourceAt
      omega
    exact (hF₃ z (by omega)).trans ((hF₂ z (by omega)).trans (hF₁ z (by omega)))

end WMI.TensorPrune.ResidualInverse
