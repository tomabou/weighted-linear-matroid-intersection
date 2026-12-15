import WMI.SearchBandTwin

/-! Compartments for the real per-slot tag pairs and compressed price
planes. These inequalities count a padded final packet, not only live
nonzero entries. -/
namespace WMI.Search.Build.BandTwin
open WMI.RAM WMI.Packed WMI.Search.Splice WMI.GX.Net.Lane
open WMI.Search.Nested.Dispatch WMI.Search.Build.Rebase.DynamicLayout WMI.Search.Gather
variable {b q r C N g line addr y H src : ℕ} {K : Type} [Field K]
variable {enc : K ≃ Fin q} {S : Slots b} {loadCost : ℕ→ℕ→ℕ}

theorem parts_count (y L : ℕ) (hl : 0<L) : WMI.Search.Stripe.Count y L (Rows.parts y L) := by
  constructor
  · unfold Rows.parts
    rw [Nat.mul_comm]
    have Q := Nat.mod_add_div (y+L-1) L
    have P := Nat.mod_lt (y+L-1) hl
    omega
  · intro j H
    by_contra! bad
    have Z : Rows.parts y L < j+1 := by
      rw [Rows.parts,Nat.div_lt_iff_lt_mul hl,Nat.add_mul,Nat.one_mul]
      omega
    omega

theorem raw_slot_room (side : Bool) (shape : S.L=2^H) (pieces : S.k=Rows.parts y S.L)
    (small : y≤C) (planesFit : planes r+1≤b) (lane : 2^H≤b) (wide : 1<b)
    (endFit : addr+headerStride r C b<2^b) :
    let B := PanelLease.panel enc S line N g r (addr+105+side.toNat*recOffset r C b) loadCost
    let M := PanelLease.metadata line N g src (B.table+2*(C+b))
    Stripe.Geom M B side addr y ∧
      B.table+2*(B.slots.k*B.slots.L)≤M.targets ∧
      addr+105≤B.table ∧
      M.targets+B.slots.k*(B.planes+1)≤B.table+recOffset r C b ∧
      B.table+recOffset r C b≤addr+headerStride r C b := by
  intro B M
  have lp : 0<S.L := by rw [shape];exact Nat.two_pow_pos _
  have length : S.k≤C := by rw [pieces];exact (Rows.parts_le lp).trans small
  have laneFit : S.L≤b := shape.symm ▸ lane
  have bound : S.k*S.L≤C+b := by
    rw [pieces,Rows.parts]
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have area := Nat.mul_le_mul_right (planes r+1) length
  have endB : B.table+recOffset r C b≤addr+headerStride r C b := by
    cases side <;> simp [B,PanelLease.panel,headerStride,recOffset,Nat.two_mul] <;> omega
  have startB : addr+105≤B.table := by unfold B PanelLease.panel;dsimp;omega
  have midB : B.table+2*y≤M.targets := by unfold M PanelLease.metadata;dsimp;omega
  have pos := parts_count y S.L lp
  rw [←pieces] at pos
  have stripeEnd : M.targets+B.slots.k*(B.planes+1)≤B.table+recOffset r C b := by
    change B.table+2*(C+b)+S.k*(planes r+1)≤B.table+recOffset r C b
    unfold recOffset
    omega
  have boundY : y<2^b := by unfold headerStride at endFit;omega
  have sizeB : addr+Gather.beginAt side+13≤B.table := by
    have S : side.toNat≤1 := by cases side <;> decide
    unfold Gather.beginAt
    omega
  refine ⟨⟨pos,planesFit,wide,laneFit,boundY,sizeB,midB,stripeEnd.trans_lt (endB.trans_lt endFit)⟩,
    ?_,startB,stripeEnd,endB⟩
  unfold M PanelLease.metadata
  dsimp [B,PanelLease.panel]
  omega

end WMI.Search.Build.BandTwin
