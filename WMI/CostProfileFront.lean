import WMI.CostProfileFrontRoom

/-! The physical work prefix for a positive node. From its already proved
left-child profile, build and invert the actual selected minor, compute
Schur coefficients natively, then reconstruct live residual placement. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge
open WMI.TensorPrune WMI.TensorPrune.Order WMI.TensorPrune.GatherSetup
open WMI.TensorPrune.AugmentBridge
variable {F : Type} [Field F] [DecidableEq F] {b q H h i p d src bits p0 : ℕ}
variable {g : Layout} {s : State b}

theorem resizeEq (h : ℕ) : 2*2^h=height (h+1) := by rw [height_eq,pow_succ,Nat.mul_comm]

def resizeParent (h : ℕ) (M : Matrix (Fin (height (h+1))) (Fin g.columns) F) :
    Matrix (Fin (2*2^h)) (Fin g.columns) F :=
  M.submatrix (Fin.cast (resizeEq h)) id

def resizeHi (h : ℕ) (U : Matrix (Fin (height h)) (Fin g.columns) F) :
    Matrix (Fin (2^h)) (Fin g.columns) F := U.submatrix (Fin.cast (height_eq h).symm) id

def frontCode (e : F ≃ Fin q) : Cmd :=
  .seq (ResidualInverse.code e) (SchurRestore.command e)

def frontTicks (q m k b : ℕ) :=
  ((15+7*q)*k+11)*(2*m)+(17*b+16)*k+
    AugmentBridge.bound q m k+GaussControl.bill k*k+74+SchurCoeffBridge.ticks m k

private theorem work_le_target (q w m k : ℕ) : w≤SchurCoeffBridge.targetAt q w m k := by
  unfold SchurCoeffBridge.targetAt augmentedAt romAt outputAt indexAt pivotAt scratchAt sourceAt
  omega

theorem front_exec (e : F ≃ Fin q) {W : Word b → Prop}
    (C : AnyAllocation e g b bits p0 H) (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (hdr : Header g s) (cur : Cursor s i (h+1) (p+1) (d+1) 1)
    (a : Addresses s g q H i h src) (slots : g.slots=2^H+1)
    {M : Matrix (Fin (height (h+1))) (Fin g.columns) F}
    (input : Resident e s g i src M) {S : Finset (Fin g.columns)}
    (Pl : Plan h (top M) S) (T : OrderedTape s (g.out (2*i)) S)
    (hfit : Groups.ABI.suffix q (workAt g q H) (2^h) T.indices.length<2^b) :
    ∃ (t : State b) (n : ℕ) (sel : Fin T.indices.length → Fin (height h))
      (I : Gauss.Square F T.indices.length),
      Exec (frontCode e) s n t ∧ n≤frontTicks q (2^h) T.indices.length b ∧
      Schur.LeftInverse (top M) sel (GatherBridge.selection T) I ∧
      Augment.Tape t (outputAt (workAt g q H) (2^h) T.indices.length)
        ((Fin.cast (height_eq h)) ∘ sel) ∧
      Broadcast.Raw e t (SchurCoeffBridge.targetAt q (workAt g q H) (2^h) T.indices.length)
        (Schur.factor (resizeHi h (bottom M)) (GatherBridge.selection T) I) ∧
      Header g t ∧ Cursor t i (h+1) (p+1) (d+1) 1 ∧ Addresses t g q H i h src ∧
      t.reg 163=word b T.indices.length ∧
      Frame s t (workAt g q H)
        (Groups.ABI.suffix q (workAt g q H) (2^h) T.indices.length-workAt g q H) := by
  let w := workAt g q H
  let m := 2^h
  let k := T.indices.length
  let U := resizeHi h (top M)
  let M' := resizeParent h M
  have eqTop (r : Fin m) (j : Fin g.columns) :
      U r j=M' (Fin.castLE (by omega) r) j := by
    have eq : Fin.castAdd (height h) (Fin.cast (height_eq h).symm r) =
        Fin.cast (resizeEq h) (Fin.castLE (by omega) r) := Fin.ext rfl
    change M (Fin.castAdd (height h) (Fin.cast (height_eq h).symm r)) j=_
    rw [eq]
    rfl
  have good : LinearIndepOn F U.col (S : Set (Fin g.columns)) := by
    let z : Fin m ≃ Fin (height h) := finCongr (height_eq h).symm
    let u := (LinearEquiv.funCongrLeft F F z)
    change LinearIndependent F (fun j : (S : Set (Fin g.columns)) => U.col j)
    have hh := Pl.correct.indep.map' u.toLinearMap u.ker
    exact hh
  have cd : k≤m := by
    have l := LinearIndependent.fintype_card_le_finrank (GatherBridge.selection_indep T U good)
    simpa [m] using l
  have mH : m≤2^H := by
    have H := V.base.geom.totalDepth
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pH : p0≤residualBase g := by unfold residualBase;have := C.margin;omega
  have hmax : height (h+1)≤2^H := by
    have H := V.base.geom.totalDepth
    rw [height_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have before := V.owner.outside pH hmax
    (show i<2*2^H by have := V.base.geom.childBound;omega)
  have hs : src+(2*m)*rowWords g q≤w := by
    change src+(2*2^h)*rowWords g q ≤ imageAt g q H (2*2^H)
    rwa [resizeEq]
  have outLo : g.out (2*i)+1+k≤w := by
    have hh := V.base.geom.childBound
    have hMul := Nat.mul_le_mul_right g.slots (show 2*i+1≤2*2^H by omega)
    rw [Nat.succ_mul] at hMul
    have hS := C.base.arena.pitch
    have hAfter := C.base.maskAfter
    have hBase := image_lo g q H (2*2^H)
    change g.out (2*i)+1+k ≤ imageAt g q H (2*2^H)
    unfold Layout.out residualBase at *
    omega
  have room := front_room (Nat.zero_lt_of_lt (e 0).isLt) (Nat.two_pow_pos h) hs outLo hfit
  have PM : PackedMat e s g src M' := by
    intro r j hj l hl hn
    exact input.matrix (Fin.cast (resizeEq h) r) j hj l hl hn
  obtain ⟨u,k₁,hsel,I,he₁,hk₁,_,tape,inv,hInv,rData,ptr,rom,r171,r172,hh,hCtl,fr⟩ :=
    ResidualInverse.exec e a hdr PM T eqTop good room.gather room.pairs room.separate outLo
      C.base.lanePos C.base.laneFit C.base.enough C.base.colsFit.le room.select room.inverse
  let sel : Fin k → Fin (height h) := Fin.cast (height_eq h).symm ∘ hsel
  have hp : Fin.cast (height_eq h) ∘ sel = hsel := by funext j; exact Fin.ext rfl
  have hInv' : Schur.LeftInverse (top M) sel (GatherBridge.selection T) I := by
    exact hInv
  have hMeta0 : g.ptr i<w := by
    have hOwn := V.base.geom.own
    have hSep := C.base.arena.sep
    have hAfter := C.base.maskAfter
    have hBase := image_lo g q H (2*2^H)
    unfold Layout.ptr residualBase at *
    change g.metadata+i < imageAt g q H (2*2^H)
    omega
  have hPar : u.mem (word b (g.ptr i))=word b src := by
    rw [fr _ (.inl (by rw [word_exact (C.base.metaFit V.base.geom.own)]; exact hMeta0))]
    exact input.pointer
  have cu : Cursor u i (h+1) (p+1) (d+1) 1 := by
    constructor <;> first
    | exact (hCtl _ (by decide) (by decide)).trans cur.node
    | exact (hCtl _ (by decide) (by decide)).trans cur.rank
    | exact (hCtl _ (by decide) (by decide)).trans cur.top
    | exact (hCtl _ (by decide) (by decide)).trans cur.depth
    | exact (hCtl _ (by decide) (by decide)).trans cur.run
    | exact (hCtl _ (by decide) (by decide)).trans cur.mode
    | exact (hCtl _ (by decide) (by decide)).trans cur.one
  let A := M'.submatrix id (GatherBridge.selection T)
  have Ac : SchurLower.bottom A=(resizeHi h (bottom M)).submatrix id (GatherBridge.selection T) := by
    ext r j
    change M (Fin.cast (resizeEq h) ((Fin.natAdd m r).cast (by omega))) (GatherBridge.selection T j)=
      M (Fin.natAdd (height h) (Fin.cast (height_eq h).symm r)) (GatherBridge.selection T j)
    congr
    apply Fin.ext
    change m+r.val=height h+r.val
    rw [height_eq]
  have hMeta : g.ptr i<SchurCoeffBridge.targetAt q w m k :=
    hMeta0.trans_le (work_le_target q w m k)
  obtain ⟨t,he₂,coeff,hHdr,hCur,hAddr,h163,fr₂⟩ :=
    SchurRestore.restored e C V cu hh hPar slots ptr rom A I rData inv
      room.height room.count room.coeff hMeta
  have htape : Augment.Tape t (outputAt w m k) hsel :=
    SchurCoeffBridge.read_frame room.coeff fr₂ tape
  have c163 : u.reg 163=word b k := ptr.width
  have hcf : Broadcast.Raw e t (SchurCoeffBridge.targetAt q w m k)
      (Schur.factor (resizeHi h (bottom M)) (GatherBridge.selection T) I) := by
    rwa [Ac] at coeff
  refine ⟨t,_,sel,I,.seq he₁ he₂,?_,hInv',hp.symm ▸ htape,hcf,hHdr,hCur,hAddr,h163.trans c163,?_⟩
  · unfold frontTicks
    unfold m k at *
    omega
  · intro z hz
    change z.val<w ∨ w+(Groups.ABI.suffix q w m k-w)≤z.val at hz
    change Frame s u w (augmentedAt q w m k+k*(2*k)+2*k-w) at fr
    change Row.Frame u t (SchurCoeffBridge.targetAt q w m k) (m*k) at fr₂
    have hw := work_le_target q w m k
    have hq : augmentedAt q w m k+k*(2*k)+2*k=SchurCoeffBridge.targetAt q w m k := rfl
    rw [hq] at fr
    unfold Groups.ABI.suffix at hz
    exact (fr₂ z (by omega)).trans (fr z (by omega))

end WMI.Cost.ProfileDriver
