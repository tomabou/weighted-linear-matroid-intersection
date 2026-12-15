import WMI.CostProfileGroupReady
import WMI.TensorSchurOperands

/-! Concrete grouped native Schur solve. Operand preparation is the
actual selected-row gather/tail/broadcast code. The remaining callback
is the actual selected member of the wide packed product family. -/
namespace WMI.Cost.ProfileDriver.Groups

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q H i h src k bits p0 p d work N deg C lease : ℕ}
variable {s orig : State b} {g : Layout} {W : Word b → Prop}

omit [Field F] in
theorem parent_before (J : PlacedValid g b q p0 H i (h+1) p d src W)
    (B : p0≤residualBase g) : src+height h*rowWords g q≤workAt g q H := by
  have hp : height (h+1)≤2^H := by
    have := J.base.geom.totalDepth
    rw [height_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have prev : src+height (h+1)*rowWords g q ≤ imageAt g q H (2*i+1) :=
    J.owner.outside B hp (show i<2*i+1 by omega)
  have lower : height h≤height (h+1) := by simp [height]
  exact ((Nat.add_le_add_left (Nat.mul_le_mul_right _ lower) _).trans prev).trans
    (image_mono _ _ _ J.base.geom.childBound.le)

theorem actual_prepare (e : F ≃ Fin q) {cap : ℕ}
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (rows : Fin k → Fin (height h)) (Q : Fin k → Fin g.columns)
    (J : Matrix (Fin k) (Fin k) F)
    (hcap : 0<cap) (kLe : k≤height h)
    (room : ABI.groupEnd q (workAt g q H) (height h) k cap lease<2^b)
    (hB : ABI.bankAt q (workAt g q H) (height h) k cap≤(N+2)^deg)
    (hA : height h*k+k*cap≤(N+2)^deg)
    (hQ : q<2^b) (hM : height h<2^b)
    (hsrc : src+height h*rowWords g q≤workAt g q H)
    (hP : g.packets=Rows.parts g.columns g.lanes)
    (hn : 0<g.columns) (hL : 0<g.lanes) (hLB : g.lanes≤b) :
    PrepareGroup e g h cap N deg
      (ABI.suffix q (workAt g q H) (height h) k)
      (ABI.groupSpan q (height h) k cap lease) lease (ABI.lowerTicks q (height h) k cap)
      M (Schur.update (top M) (bottom M) rows Q J)
      (Ready e g H i h src M rows (Schur.factor (bottom M) Q J) orig) (ABI.lower e) := by
  intro u off rem G htot pos U
  let m := height h
  let w := workAt g q H
  let cols := min rem cap
  let X := Schur.factor (bottom M) Q J
  have BW : ABI.Boot u w m k cap :=
    ⟨U.addresses.work,U.addresses.height.trans (congrArg (word b) (height_eq h).symm),U.selected,G.cursor.cap⟩
  have R := ABI.geom (cols:=cols) hQ hM kLe (min_le_right rem cap) room
  have cut := ABI.cut G hP hn hL htot pos hcap
  obtain ⟨v,ev,pins,fr,args,lft,rgt⟩ := ABI.lower_exec e (M:=top M) rows X
    U.resident.matrix.top U.tape U.factor BW U.addresses.source U.addresses.rowPitch
    G.group.offset G.group.columns G.group.tail U.header.lanes cut hsrc hL hLB R
  have bill : ABI.lowerTicks q m k cols≤ABI.lowerTicks q m k cap := by
    unfold ABI.lowerTicks WMI.PivotCache.IndexCopy.rectCost WMI.PivotCache.IndexCopy.lineCost
    gcongr
    all_goals exact min_le_right rem cap
  refine ⟨v,_,ev,bill,pins,fr,⟨{
    bank := word b (ABI.bankAt q w m k cap)
    alphabet := m*k+k*cols
    X := 0
    Z := m*k
    inner := k
    U := fun _ => X
    V := SchurTile.rhs (top M) rows off cols
    args := args
    bankLow := ?_
    bankHigh := ?_
    bound := R.bankWord.trans_le hB
    alphaBound := (Nat.add_le_add_left (Nat.mul_le_mul_left k (min_le_right rem cap)) _).trans hA
    leftBound := by rw [Nat.zero_add];exact Nat.le_add_right _ _
    rightBound := le_rfl
    innerBound := kLe
    left := fun l _ => lft l
    right := rgt
    law := ABI.schur_law M rows Q J
    }⟩⟩
  · rw [R.bankWord]
    exact Nat.le_add_right _ _
  · rw [R.bankWord]
    exact ABI.product_end

def actualGroup (e : F ≃ Fin q) (mul : Cmd) : Cmd :=
  .seq (ABI.lower e) (.seq mul (Tile.post e))

def groupFee (q m k cap mulFee : ℕ) :=
  ABI.lowerTicks q m k cap+mulFee+tariff q*(m*cap)

theorem execute_driver (e : F ≃ Fin q) (geom : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W) (R : ResidualRoom g b q H work)
    (fit : ABI.groupEnd q (workAt g q H) (height h) k ((2^h)^C) lease≤workAt g q H+work)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (rows : Fin k → Fin (height h)) (Q : Fin k → Fin g.columns) (J : Matrix (Fin k) (Fin k) F)
    (init : Ready e g H i h src M rows (Schur.factor (bottom M) Q J) orig s)
    (mul : Cmd) (fee : ℕ)
    (LM : MultiplyGroup (b:=b) e g h ((2^h)^C) N deg
      (ABI.suffix q (workAt g q H) (height h) k)
      (ABI.groupSpan q (height h) k ((2^h)^C) lease) lease fee
      M (Schur.update (top M) (bottom M) rows Q J) mul)
    (kLe : k≤height h)
    (hB : ABI.bankAt q (workAt g q H) (height h) k ((2^h)^C)≤(N+2)^deg)
    (hA : height h*k+k*((2^h)^C)≤(N+2)^deg)
    (hP : g.packets=Rows.parts g.columns g.lanes) (hn : 0<g.columns)
    (colsFit : g.columns<2^b) (totalFit : g.packets<2^b) (capFit : (2^h)^C<2^b)
    (one : 1<2^b) :
    ∃ t n, Exec (drive C (actualGroup e mul)) s n t ∧
      n≤(groupFee q (height h) k ((2^h)^C) fee+12)*Rows.parts g.packets ((2^h)^C)+C+10 ∧
      Header g t ∧ t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧
      (∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=orig.reg z) ∧
      CoreFrame s t g q H i h work ∧
      PackedMat e t g (imageAt g q H (2*i+1)) (Schur.update (top M) (bottom M) rows Q J) := by
  let cap := (2^h)^C
  let w := workAt g q H
  let m := height h
  let X := Schur.factor (bottom M) Q J
  let Y := Schur.update (top M) (bottom M) rows Q J
  let P := Ready e g H i h src M rows X orig
  have hCap : 0<cap := Nat.pow_pos (Nat.two_pow_pos _)
  have hm : 0<m := by unfold m;rw [height_eq]; exact Nat.two_pow_pos _
  have hmF : m<2^b := by
    have hs := (geom.scope V.base).size
    have hd := geom.base.arena.ptrFit
    unfold m
    simp only [height] at hs
    omega
  have fit' := fit.trans_lt R.fit
  have srcBound := parent_before V (show p0≤residualBase g by have := geom.margin;unfold residualBase;omega)
  have LP : PrepareGroup e g h cap N deg (ABI.suffix q w m k)
      (ABI.groupSpan q m k cap lease) lease (ABI.lowerTicks q m k cap) M Y P (ABI.lower e) :=
    actual_prepare (i:=i) e M rows Q J hCap kLe fit' hB hA
      (by have := geom.margin;have := geom.base.maskFit;omega) hmF srcBound hP hn
      geom.base.lanePos geom.base.laneFit
  have K : Kernel e g H i h cap (lastLanes g) work (groupFee q m k cap fee) Y P
      (actualGroup e mul) :=
    group_compose e geom V R hP hn geom.base.lanePos hCap ABI.prefix_start fit M Y P
      (fun A => ⟨A.header,A.addresses,A.resident⟩)
      (fun A => A.writes geom V R fit) (ABI.lower e) mul LP LM (tile_fee e hm hCap)
  obtain ⟨t,n,run,pay,out,fr,hY⟩ :=
    drive_exec e Y P Ready.inv _ _ C K init.addresses init.header
      (fun t E => init.pre E (prelude_mem E)) hP hn geom.base.lanePos totalFit colsFit one capFit
      (image_fit V) (by have := R.fit;omega)
  exact ⟨t,n,run,pay,out.header,out.addresses.target.trans init.addresses.target.symm,
    out.addresses.metaRight.trans init.addresses.metaRight.symm,out.phase,fr,hY⟩

end WMI.Cost.ProfileDriver.Groups

