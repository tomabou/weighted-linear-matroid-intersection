import WMI.TensorSchurRestore
import WMI.CostProfileGroupRoom

/-! Uniform physical room for the native gather, selected inverse and
coefficient stages. All three reuse one bounded work prefix. -/
namespace WMI.Cost.ProfileDriver
open WMI.TensorPrune WMI.TensorPrune.GatherSetup WMI.TensorPrune.AugmentBridge
open WMI.PivotCache.FieldInit (span)

structure FrontRoom (b q w m k src rowPitch tape : ℕ) : Prop where
  gather : GatherBlock.Room b src (sourceAt w k) w (2*m) k rowPitch
  pairs : IndexPairs.Room b (tape+1) w k
  separate : WMI.Cost.Merge.Apart src ((2*m)*rowPitch) w (2*k)
  select : SelectLoop.Room b q k (geo q w m k) m
  inverse : GaussControl.Room b q k (augmentedAt q w m k)
    (augmentedAt q w m k+k*(2*k)) (geo q w m k).times (geo q w m k).minus (geo q w m k).inv
  coeff : Groups.ABI.suffix q w m k≤2^b
  count : k<2^b
  height : m<2^b

theorem front_room {b q w m k src rowPitch tape : ℕ}
    (hq : 0<q) (hm : 0<m)
    (hs : src+(2*m)*rowPitch≤w) (ht : tape+1+k≤w)
    (hf : Groups.ABI.suffix q w m k<2^b) : FrontRoom b q w m k src rowPitch tape := by
  have bw : w≤sourceAt w k := Nat.le_add_right _ _
  have ws : sourceAt w k+(2*m)*k≤scratchAt w m k := le_rfl
  have ns : scratchAt w m k≤pivotAt w m k := Nat.le_add_right _ _
  have np : pivotAt w m k ≤ indexAt w m k := Nat.le_add_right _ _
  have ni : indexAt w m k+m≤outputAt w m k := le_rfl
  have nr : outputAt w m k+m≤romAt w m k := le_rfl
  have nq : romAt w m k+2*span q≤augmentedAt q w m k := le_rfl
  have nt : augmentedAt q w m k+k*(2*k)+2*k≤SchurCoeffBridge.targetAt q w m k := le_rfl
  have nc : SchurCoeffBridge.targetAt q w m k≤Groups.ABI.suffix q w m k := Nat.le_add_right _ _
  have sr := ns.trans (np.trans ((Nat.le_add_right _ m).trans (ni.trans ((Nat.le_add_right _ m).trans nr))))
  have sa : scratchAt w m k ≤ augmentedAt q w m k := sr.trans ((Nat.le_add_right _ _).trans nq)
  have wa := bw.trans ((Nat.le_add_right _ _).trans (ws.trans sa))
  have hw : 2*k<2^b := by
    have hb : 2*k≤sourceAt w k := Nat.le_add_left _ _
    exact (hb.trans ((Nat.le_add_right _ _).trans (ws.trans (sa.trans (Nat.le_trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans nt)) nc))))).trans_lt hf
  have ha : 2*m<2^b := by
    have hhalf : m≤outputAt w m k := by unfold outputAt; omega
    have hz : 2*m≤romAt w m k := by unfold romAt; omega
    have hfit : romAt w m k≤Groups.ABI.suffix q w m k :=
      ((Nat.le_add_right _ _).trans nq).trans
        (((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans nt)).trans nc)
    exact (hz.trans hfit).trans_lt hf
  have hqFit : q<2^b := by
    have qSpan : q≤2*span q := by unfold span;omega
    have qAug : q≤augmentedAt q w m k := qSpan.trans ((Nat.le_add_left _ _).trans nq)
    exact (qAug.trans (((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans nt)).trans nc)).trans_lt hf
  have wFit : w<2^b :=
    (wa.trans (((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans nt)).trans nc)).trans_lt hf
  have srcFit : sourceAt w k+(2*m)*k<2^b := (ws.trans (sa.trans
    (((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans nt)).trans nc))).trans_lt hf
  have mFit : m<2^b := by omega
  have kFit : k<2^b := by omega
  have one : 1<2^b := by omega
  have two : 1<b := by
    by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have endFit : augmentedAt q w m k≤2^b :=
    (((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans nt)).trans nc).trans hf.le
  have pairFit : w+2*k<2^b := by
    have eq : sourceAt w k=w+2*k := rfl
    rw [←eq]
    omega
  refine ⟨⟨by omega,srcFit,pairFit,.inl (hs.trans bw),.inl (le_refl _),ha⟩,
    ⟨ht.trans_lt wFit,pairFit,.inl ht,two⟩,.inl hs,
    geometry_room one hqFit mFit kFit (nq.trans endFit),
    ⟨hw,nt.trans (nc.trans hf.le),le_rfl,?_,?_,?_,hqFit,one⟩,hf.le,kFit,mFit⟩
  all_goals
    simp only [geo,augmentedAt,span,WMI.PivotCache.FieldInit.times,WMI.PivotCache.FieldInit.inverse]
    omega

end WMI.Cost.ProfileDriver
