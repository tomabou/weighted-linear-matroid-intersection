import WMI.PackedTileProtocol

/-! Complete physical tiled multiplication from the standard Call.Args
to the same Call.Product contract. The only numerical parameter is the
certified thin accelerated multiplier; all tiling, padding, accumulation
and caller-register restoration are charged native commands. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.PivotCache
noncomputable section
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q bank p k w X Y lease owner capIn : ℕ}
variable {s : State b} {off : Word b} {enc : F ≃ Fin q} {inner : Cmd} {α time : ℝ}

def nativeFee (q p k w fee : ℕ) :=
  49+4*Spill.regs.length+6*depth (cap p w)+Zero.ticks p w q+
    (if 0<p ∧ 0<k ∧ 0<w then totalFee p k w (cap p w) (depth (cap p w)) fee else 0)

theorem runtime_saves (z : Reg) (hz : 242<z.val) : Rows.saves z runtime=true := by
  have ne (x : Reg) (hx : x.val≤242) : z≠x := by rintro rfl;omega
  have high := Bank.limit_saves z (.inr (by omega))
  simp [runtime,initial,minChoice,capacityTail,block,Rows.saves,Rows.silent,high,
    ne 240 (by decide),ne 241 (by decide),ne 242 (by decide),ne 214 (by decide),ne 215 (by decide),
    ne 234 (by decide),ne 238 (by decide),ne 227 (by decide),ne 217 (by decide),ne 222 (by decide)]

theorem native_exec (H : Call.Args s off bank capIn X Y p k w)
    (high : PanelKernel.High inner)
    (family : 0 < cap p w → LocalFamily enc inner b (cap p w) (Spill.leaseBase off.val bank p w q) lease α time)
    (R : WholeRoom b q p k w (off.val+X*q) (off.val+Y*q)
      (Spill.resultBase off.val bank q) (Spill.tempBase off.val bank p w q)
      (Spill.leaseBase off.val bank p w q) lease)
    (heap : Spill.leaseBase off.val bank p w q+lease≤off.val+owner) (ownerFit : off.val+owner<2^b)
    (words : p*w<2^b) (square : (cap p w+1)*(cap p w+1)<2^b)
    (leftPitch : k*q<2^b) (rightPitch : w*q<2^b) (big : 1<2^b)
    (exp : 2≤α) (zeroText : (Zero.code enc).span<2^b)
    (tileText : (accumulateCode enc inner).span<2^b) :
    ∃ t ticks, Exec (native enc inner) s ticks t ∧
      ticks≤nativeFee q p k w (TileFee q (cap p w) α time) ∧
      Call.Product enc s t off owner X Y p k w (Spill.resultBase off.val bank q) (w*q) := by
  let U := off.val+X*q
  let V := off.val+Y*q
  let C := Spill.resultBase off.val bank q
  let arch := Spill.archiveBase off.val bank p w q
  let tmp := Spill.tempBase off.val bank p w q
  let tile := Spill.leaseBase off.val bank p w q
  let u := cap p w
  let D := depth u
  let fee := TileFee q u α time
  have rf : C+p*w*q≤arch := by
    change C+p*w*q≤C+(p+1)*w*q
    exact Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.mul_le_mul_right w (Nat.le_succ p))) _
  have ra : arch≤tmp := Nat.le_add_right _ _
  have poss : 0<b := by by_contra! h;have := Nat.eq_zero_of_le_zero h;simp [this] at big
  obtain ⟨saved,Eₛ,Aₛ,Mₛ,rarch,rU,rV,rC,rT,rL,rP,rK,rW⟩ :=
    Spill.save_exec H (show tile<2^b from by have Hroom : tile+lease<2^b := R.space;omega)
  obtain ⟨setup,c₀,E₀,B₀,I₀,M₀⟩ := runtime_exec rP rW rK R.pFit R.wFit square
  have pins (z : Reg) (hz : 242<z.val) : setup.reg z=saved.reg z :=
    Rows.saved E₀ z (runtime_saves z hz)
  have S₀ : Static setup p k w U V C tmp tile :=
    ⟨I₀.rows,I₀.inner,I₀.cols,(pins 243 (by decide)).trans rU,(pins 244 (by decide)).trans rV,
      (pins 245 (by decide)).trans rC,(pins 246 (by decide)).trans rT,(pins 247 (by decide)).trans rL⟩
  have ra₀ := (pins 248 (by decide)).trans rarch
  have zfit : C+p*w*q≤2^b := by
    have Hroom : tile+lease<2^b := R.space
    have hg := R.guard
    have ht := R.padding
    omega
  obtain ⟨start,Z,_,ZF,ZV,ZR⟩ := Zero.exec (e:=enc) ⟨S₀.result,S₀.rows,S₀.cols⟩ poss zfit words zeroText
  have K₀ : Carry saved start p k w U V C tmp tile lease arch u D := by
    refine ⟨⟨(ZR 240 (by decide)).trans S₀.rows,(ZR 241 (by decide)).trans S₀.depth,
      (ZR 242 (by decide)).trans S₀.cols,(ZR 243 (by decide)).trans S₀.left,
      (ZR 244 (by decide)).trans S₀.right,(ZR 245 (by decide)).trans S₀.result,
      (ZR 246 (by decide)).trans S₀.scratch,(ZR 247 (by decide)).trans S₀.tile⟩,
      ⟨(ZR 217 (by decide)).trans I₀.outer.cap,(ZR 222 (by decide)).trans I₀.colCap,
       (ZR 227 (by decide)).trans I₀.depthCap,(ZR 248 (by decide)).trans ra₀⟩,?_⟩
    intro z hz
    refine (ZF z ?_).trans (congrFun M₀ z)
    have ht : C+p*w*q≤tile := rf.trans (ra.trans ((Nat.le_add_right _ _).trans R.padding))
    rcases hz with lo|mid|hi
    · exact .inl lo
    · exact .inr (rf.trans mid.1)
    · exact .inr (ht.trans ((Nat.le_add_right _ _).trans hi))
  have first : Exact enc saved start U V C (stripDone k 0) p k w := by
    intro l A B _ _ i j
    simpa [stripDone,prefix_zero] using ZV l i j
  let gate := execute nonempty start
  have gateC : Carry saved gate p k w U V C tmp tile lease arch u D := by
    apply K₀.pure (t:=gate) rfl
    intro z hz
    have lo : 90<z.val := by
      simp only [CoreRegs,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide
    have ne (x : Reg) (h : x.val≤90) : z≠x := by rintro rfl;omega
    exact Rows.saved (block_exec _ _) z (by
      simp [nonempty,block,Rows.saves,Rows.silent,ne 88 (by decide),ne 89 (by decide),ne 90 (by decide)])
  have gateR : rowAxis.Cursor gate 0 p u :=
    ⟨(ZR 214 (by decide)).trans I₀.outer.offset,(ZR 215 (by decide)).trans I₀.outer.left,gateC.pins.row⟩
  have firstGate := first.pure (t:=gate) (by rfl)
  have body : ∃ t j, Exec (runBody enc inner) start j t ∧ j≤8+(if 0<p ∧ 0<k ∧ 0<w then totalFee p k w u D fee else 0) ∧
      Carry saved t p k w U V C tmp tile lease arch u D ∧ Exact enc saved t U V C (stripDone k p) p k w := by
    by_cases empty : p=0 ∨ k=0 ∨ w=0
    · refine ⟨gate,7,run_body_zero enc inner K₀.static R.pFit R.kFit R.wFit big empty,
        by omega,gateC,?_⟩
      rcases empty with pz|kz|wz
      · intro l A B L R x y
        exact Fin.elim0 (pz ▸ x)
      · intro l A B L R x y
        have H := firstGate l A B L R x y
        simpa [stripDone,kz,prefix_zero] using H
      · intro l A B L R x y
        exact Fin.elim0 (wz ▸ y)
    · have hp : 0<p := by omega
      have hk : 0<k := by omega
      have hw : 0<w := by omega
      have uPos : 0<u := (capacity_pos hp hw).1
      have dPos : 0<D := (capacity_pos hp hw).2
      have uf : u<2^b := (Nat.min_le_left p w).trans_lt R.pFit
      have df : D<2^b := (Nat.sqrt_le_self _).trans_lt uf
      let T := exactProtocol (entry:=saved) (⟨R,hp,uPos,rfl,rf,ra,rightPitch,leftPitch⟩ :
        AllFits b q p k w U V C tmp tile lease u D arch) high (family uPos) exp tileText
      obtain ⟨t,j,E,Hj,O⟩ := stack_exec T gateR ⟨gateC,firstGate⟩ uPos uf R.pFit R.wFit dPos df R.kFit
      refine ⟨t,8+j,run_body_yes enc inner K₀.static R.pFit R.kFit R.wFit big hp hk hw E,?_,O⟩
      rw [ite_eq_left ⟨hp,hk,hw⟩]
      exact Nat.add_le_add_left Hj _
  obtain ⟨u₁,j,Eu,Ju,Cu,out⟩ := body
  let done := execute (resultRegs q) u₁
  obtain ⟨lPtr,lStride,oldReg,oldMem⟩ := return_regs Cu.static (q:=q)
  have savedBeforeRestore : Bank.Archive s done arch Spill.regs :=
    Aₛ.frame (by change tmp≤_;have R₀ := R.space;have R₁ := R.padding;omega)
      (fun z lo hi => (congrFun oldMem z).trans (Cu.mem z (.inr (.inl ⟨lo,hi⟩))))
  obtain ⟨t,Eᵣ,P,M,ptr,stride⟩ :=
    Spill.restore_exec (start:=s) (oldReg.trans Cu.pins.save) savedBeforeRestore
  have go := Exec.seq Eₛ (Exec.seq E₀ (Exec.seq Z (Exec.seq Eu (Exec.seq
    (block_exec (resultRegs q) u₁) Eᵣ))))
  refine ⟨t,_,go,?_,ptr.trans lPtr,stride.trans lStride,?_,le_rfl,?_,ownerFit,R.pFit,R.wFit,R.qFit,P,?_,?_⟩
  · unfold nativeFee
    change 18+2*Spill.regs.length+(c₀+(Zero.ticks p w q+(j+(3+(2+2*Spill.regs.length))))) ≤
      49+4*Spill.regs.length+6*D+Zero.ticks p w q+
        (if 0<p ∧ 0<k ∧ 0<w then totalFee p k w u D fee else 0)
    have cr : c₀≤18+6*D := B₀
    omega
  · exact Nat.le_add_right _ _
  · change C+p*(w*q)≤off.val+owner
    rw [← Nat.mul_assoc]
    exact rf.trans (ra.trans (((Nat.le_add_right _ _).trans R.padding).trans
      ((Nat.le_add_right _ _).trans heap)))
  · intro z hz
    rw [M,oldMem]
    have hf : z.val<C ∨ tile+lease≤z.val := hz.imp
      (fun h => h.trans_le (Nat.le_add_right _ _)) (fun h => heap.trans h)
    refine (Cu.mem z (hf.imp id Or.inr)).trans (Mₛ z ?_)
    rcases hf with lo|hi
    · exact .inl (lo.trans_le ((Nat.le_add_right _ _).trans rf))
    · have harch : arch+Spill.regs.length≤tile := Nat.le_add_right _ _
      exact .inr (harch.trans ((Nat.le_add_right _ _).trans hi))
  · intro l A B LA LB i j
    have la : Call.RowsAt enc saved l U (k*q) A :=
      lane_unchanged enc LA (fun x y z => Mₛ _ (.inl (by
        have h1 := Nat.mul_le_mul_right (k*q) (Nat.succ_le_of_lt x.isLt)
        have h2 := Nat.mul_le_mul_right q (Nat.succ_le_of_lt y.isLt)
        rw [Nat.succ_mul] at h1 h2
        have h := z.isLt
        have lo : U+x.val*(k*q)+y.val*q+z.val<C := by
          have L : U+p*(k*q)≤C := by simpa only [Nat.mul_assoc] using R.left
          omega
        have o : C<2^b := ((Nat.le_add_right C (p*w*q)).trans (rf.trans (ra.trans ((Nat.le_add_right _ _).trans R.padding)))).trans_lt
          ((Nat.le_add_right _ _).trans_lt R.space)
        rw [word_exact (lo.trans o)]
        exact lo.trans_le ((Nat.le_add_right _ _).trans rf))))
    have lb : Call.RowsAt enc saved l V (w*q) B :=
      lane_unchanged enc LB (fun x y z => Mₛ _ (.inl (by
        have h1 := Nat.mul_le_mul_right (w*q) (Nat.succ_le_of_lt x.isLt)
        have h2 := Nat.mul_le_mul_right q (Nat.succ_le_of_lt y.isLt)
        rw [Nat.succ_mul] at h1 h2
        have h := z.isLt
        have lo : V+x.val*(w*q)+y.val*q+z.val<C := by
          have L : V+k*(w*q)≤C := by simpa only [Nat.mul_assoc] using R.right
          omega
        have o : C<2^b := ((Nat.le_add_right C (p*w*q)).trans (rf.trans (ra.trans ((Nat.le_add_right _ _).trans R.padding)))).trans_lt
          ((Nat.le_add_right _ _).trans_lt R.space)
        rw [word_exact (lo.trans o)]
        exact lo.trans_le ((Nat.le_add_right _ _).trans rf))))
    have H := (out.pure (M.trans oldMem)) l A B la lb i j
    simpa only [stripDone,ite_eq_left i.isLt,prefix_full] using H

end
end WMI.Packed.Tile
