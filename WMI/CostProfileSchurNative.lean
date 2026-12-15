import WMI.CostProfileFrontReady
import WMI.CostProfileEmptyBranch

/-! The positive Schur residual on one compiled instruction trace. The
numerical assumptions below concern only a genuine native wide product
family, its address fit and measured fee. No selected inverse or
precomputed product output appears as an input assumption. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge
open WMI.TensorPrune WMI.TensorPrune.Order WMI.TensorPrune.Residual
variable {F : Type} [Field F] [DecidableEq F]
variable {b q H h i p d src bits p0 work N deg C lease : ℕ}
variable {g : Layout} {s : State b}

def positiveCode (e : F ≃ Fin q) (C : ℕ) (mul : Cmd) : Cmd :=
  .seq (frontCode e) (Groups.drive C (Groups.actualGroup e mul))

def positiveTicks (q m k b C P cap fee : ℕ) :=
  frontTicks q m k b+(Groups.groupFee q m k cap fee+12)*Rows.parts P cap+C+10

theorem exec_positive (e : F ≃ Fin q) {W : Word b → Prop}
    (geom : AnyAllocation e g b bits p0 H) (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (hdr : Header g s) (cur : Cursor s i (h+1) (p+1) (d+1) 1) (a : Addresses s g q H i h src)
    (slots : g.slots=2^H+1) {M : Matrix (Fin (height (h+1))) (Fin g.columns) F}
    (input : Resident e s g i src M) {S : Finset (Fin g.columns)} (Pl : Plan h (top M) S)
    (T : OrderedTape s (g.out (2*i)) S)
    (R : ResidualRoom g b q H work)
    (fit : Groups.ABI.groupEnd q (workAt g q H) (height h) T.indices.length ((2^h)^C) lease≤
      workAt g q H+work)
    (hB : Groups.ABI.bankAt q (workAt g q H) (height h) T.indices.length ((2^h)^C)≤(N+2)^deg)
    (hA : height h*T.indices.length+T.indices.length*((2^h)^C)≤(N+2)^deg)
    (hP : g.packets=Rows.parts g.columns g.lanes) (hn : 0<g.columns)
    (totalFit : g.packets<2^b) (capFit : (2^h)^C<2^b)
    (mul : Cmd) (fee : ℕ)
    (LM : ∀ (Y : Matrix (Fin (height h)) (Fin g.columns) F),
      Groups.MultiplyGroup (b:=b) e g h ((2^h)^C) N deg
        (Groups.ABI.suffix q (workAt g q H) (height h) T.indices.length)
        (Groups.ABI.groupSpan q (height h) T.indices.length ((2^h)^C) lease) lease fee M Y mul) :
    ∃ (t : State b) (n : ℕ) (L : (Fin (height h) → F) →ₗ[F] (Fin (height h) → F)),
      Exec (positiveCode e C mul) s n t ∧
      n≤positiveTicks q (2^h) T.indices.length b C g.packets ((2^h)^C) fee ∧
      Header g t ∧
      (∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=s.reg z) ∧
      t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧ CoreFrame s t g q H i h work ∧
      (∀ j ∈ S, col (bottom M) j = L (col (top M) j)) ∧
      PackedMat e t g (imageAt g q H (2*i+1))
        (Matrix.of fun j x => lower (col (top M)) (col (bottom M)) L x j) := by
  have fitPre : Groups.ABI.suffix q (workAt g q H) (height h) T.indices.length≤workAt g q H+work :=
    (Nat.le_add_right _ _).trans fit
  obtain ⟨u,n,sel,I,hu,hnu,hI,ready,fr₀⟩ :=
    front_ready e geom V hdr cur a slots input Pl T R fitPre
  have hK : T.indices.length≤height h := by
    have hn := LinearIndependent.fintype_card_le_finrank
      (GatherBridge.selection_indep T (top M) Pl.correct.indep)
    simpa using hn
  obtain ⟨t,k,he,pay,H,ht171,ht172,phase,fr,Y⟩ :=
    Groups.execute_driver e geom V R fit M sel (GatherBridge.selection T) I ready
      mul fee (LM _) hK hB hA hP hn geom.base.colsFit totalFit capFit
      (Nat.one_lt_two_pow (by have := geom.base.size;omega))
  let L := Schur.realized (bottom M) sel (GatherBridge.selection T) I
  have ha : ∀ j ∈ S, col (bottom M) j = L (col (top M) j) :=
    Schur.agrees _ _ _ _ _ hI (fun _ hj => SchurRestore.for_selection T hj)
  have hb : Schur.update (top M) (bottom M) sel (GatherBridge.selection T) I =
      Matrix.of fun j x => lower (col (top M)) (col (bottom M)) L x j :=
    Schur.actual_update _ _ _ _ _
  refine ⟨t,_,L,.seq hu he,?_,H,phase,
    ht171.trans (ready.addresses.target.trans a.target.symm),
    ht172.trans (ready.addresses.metaRight.trans a.metaRight.symm),fr₀.trans fr,ha,hb ▸ Y⟩
  unfold positiveTicks
  rw [height_eq] at pay
  omega

end WMI.Cost.ProfileDriver
