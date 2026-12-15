import WMI.PackedTileGather
import WMI.PivotPanelKernel

/-! A fully executed strided tabulation step for one multiplication tile.
The same command accepts an arbitrary old destination accumulator. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q p k w : ℕ} {e : F ≃ Fin q} {s t : State b}
  {off : Word b} {X Y bank u a ad c cd dst ds tmp lease : ℕ}

def accumulateCode (e : F ≃ Fin q) (inner : Cmd) :=
  Cmd.seq (inputs q) (.seq inner (PlaneFlush.afterProduct e))

theorem accumulate_exec {inner : Cmd} {α time : ℝ}
    (A : Call.Args s off bank u X Y p k w) (D : Ports s a ad c cd)
    (RA : Gather.Room b a (off.val+X*q) ad (k*q) p (k*q))
    (RB : Gather.Room b c (off.val+Y*q) cd (w*q) k (w*q))
    (sep : Gather.Separated (off.val+X*q) (k*q) p (k*q) c (off.val+Y*q) cd (w*q) k (w*q))
    (loX : (X+p*k)*q≤lease) (loY : (Y+k*w)*q≤lease)
    (P : PanelKernel.Patch s dst tmp p w ds) (dWidth : w*q≤ds)
    (dEnd : dst+p*ds≤tmp) (tEnd : tmp+q≤off.val)
    (kernel : ∀ v : State b, Call.Args v off bank u X Y p k w →
      ∃ z ticks ptr step, Exec inner v ticks z ∧ ((ticks+1:ℕ):ℝ)≤time*(u:ℝ)^α ∧
        Call.Product e v z off lease X Y p k w ptr step)
    (text : (accumulateCode e inner).span<2^b) :
    ∃ t ticks, Exec (accumulateCode e inner) s ticks t ∧
      RAM.run (compile (accumulateCode e inner)) (ticks+1) (word b 0) s=some t ∧
      ((ticks+1:ℕ):ℝ)≤time*(u:ℝ)^α+(inputTicks q p k w+2+PlaneRect.rectCost q p w:ℕ) ∧
      (∀ l : Fin b, ∀ (U : Matrix (Fin p) (Fin k) F) (V : Matrix (Fin k) (Fin w) F)
        (W : Matrix (Fin p) (Fin w) F), Call.RowsAt e s l a ad U → Call.RowsAt e s l c cd V →
        Call.RowsAt e s l dst ds W → Call.RowsAt e t l dst ds (W+U*V)) ∧
      (∀ z : Word b, (∀ i<p, z.val<dst+i*ds ∨ dst+i*ds+w*q≤z.val) →
        (z.val<tmp ∨ tmp+q≤z.val) → (z.val<off.val ∨ off.val+lease≤z.val) → t.mem z=s.mem z) := by
  obtain ⟨v,ex,ports,read,frame⟩ := inputs_exec (e:=e) A D RA RB sep
  obtain ⟨z,k₀,f,sl,go,bill,Q⟩ := kernel v ports
  obtain ⟨z₀,z₁,low,stride,upper,fit,pr,pw,pq,save,fr,prod⟩ := Q
  have keep (r : Reg) (hr : 139≤r.val) (h : r.val<180) (h₀ : r≠149) (h₁ : r≠150) (h₂ : r≠254) :
      z.reg r=s.reg r :=
    (save _ hr h₀ h₁ h₂).trans (Rows.saved ex _ (input_saves _ _ (Or.inl h)))
  let y := execute PlaneFlush.stitch z
  have AR : PlaneRect.Registers y dst f tmp p w ds sl := by
    refine ⟨(keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.left,
      z₀,(keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.dStride,
      z₁,(keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.rows,
      (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.cols,
      (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.temp,
      (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.one⟩
  have B : PlaneRect.Room b q dst f tmp p w ds sl :=
    ⟨by omega,by omega,by omega,pr,pw,pq,dWidth,stride,Or.inl dEnd,Or.inr (by omega),Or.inl (by omega)⟩
  obtain ⟨t,run,frm,lab⟩ := PlaneRect.rect_exec e AR B
  let ticks := inputTicks q p k w+(k₀+(2+PlaneRect.rectCost q p w))
  have full : Exec (accumulateCode e inner) s ticks t :=
    .seq ex (.seq go (.seq (block_exec _ _) run))
  have fl : off.val+X*q+p*(k*q)≤off.val+lease := by
    rw [show off.val+X*q+p*(k*q)=off.val+(X+p*k)*q by ring]
    exact Nat.add_le_add_left loX _
  have fr' : off.val+Y*q+k*(w*q)≤off.val+lease := by
    rw [show off.val+Y*q+k*(w*q)=off.val+(Y+k*w)*q by ring]
    exact Nat.add_le_add_left loY _
  have stable (i : Word b) (hi : i.val<off.val ∨ off.val+lease ≤ i.val) : y.mem i=s.mem i := by
    change z.mem i=s.mem i
    exact (fr i hi).trans (frame i (hi.imp (fun h=>h.trans_le (Nat.le_add_right _ _)) (fun h=>fl.trans h))
      (hi.imp (fun h=>h.trans_le (Nat.le_add_right _ _)) (fun h=>fr'.trans h)))
  refine ⟨t,ticks,full,full.run_compile text,?_,?_,fun i a b c => (frm i a b).trans (stable i c)⟩
  · unfold ticks
    push_cast at bill ⊢
    linarith
  · intro l U V W lu rv old i j
    have D := (read l U V lu rv)
    have lslot : Call.RowsAt e y l f sl (U*V) :=
      fun i j v => by rw [hit];exact (prod l _ _ D.1 D.2 i j) v
    have old' : Call.RowsAt e y l dst ds W := by
      intro a c zz
      rw [hit,RowMajor.slot_word]
      have h := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt a.isLt)
      rw [Nat.succ_mul] at h
      have v := Nat.mul_le_mul_right q (Nat.succ_le_of_lt c.isLt)
      rw [Nat.succ_mul] at v
      have zz' := (e zz).isLt
      have h' : dst+a.val*ds+c.val*q+(e zz).val<off.val := by omega
      rw [stable _ (Or.inl (by rw [word_exact (h'.trans off.isLt)];exact h'))]
      simpa only [hit,RowMajor.slot_word] using old a c zz
    exact lab i.val i.isLt j.val j.isLt l _ _ (old' i j) (lslot i j)

theorem accumulate_saves {inner : Cmd} (h : PanelKernel.High inner)
    (z : Reg) (hz : 198 ≤ z.val) (hn : z≠254) :
    Rows.saves z (accumulateCode e inner)=true :=
  (Bool.and_eq_true _ _).mpr ⟨input_saves _ _ (Or.inr (by omega)),
    (Bool.and_eq_true _ _).mpr ⟨h z (by omega) hn,PanelKernel.patch_high e z (by omega) hn⟩⟩

theorem overhead_bound (hu : 0<u) (hp : p≤u) (hk : k≤u) (hw : w≤u) :
    inputTicks q p k w+2+PlaneRect.rectCost q p w≤(68+25*q+12*q*q)*(u*u) := by
  have hU : u≤u*u := Nat.le_mul_of_pos_right _ hu
  have hP : p≤u*u := hp.trans hU
  have hK : k≤u*u := hk.trans hU
  have hPk := Nat.mul_le_mul hp hk
  have hKw := Nat.mul_le_mul hk hw
  have hPw := Nat.mul_le_mul hp hw
  have one : 1≤u*u := Nat.mul_pos hu hu
  have a := Nat.mul_le_mul_left 27 one
  have cp := Nat.mul_le_mul_left 18 hP
  have ck := Nat.mul_le_mul_left 9 hK
  have f := Nat.mul_le_mul_left (7*q) hPk
  have g := Nat.mul_le_mul_left (7*q) hKw
  have z := Nat.mul_le_mul_left (14+q*11+q*q*12) hPw
  rw [show inputTicks q p k w+2+PlaneRect.rectCost q p w=
    27+18*p+9*k+(7*q)*(p*k)+(7*q)*(k*w)+(14+q*11+q*q*12)*(p*w) by
      unfold inputTicks PlaneRect.rectCost PlaneRect.lineCost;ring,
    show (68+25*q+12*q*q)*(u*u)=
      27*(u*u)+18*(u*u)+9*(u*u)+(7*q)*(u*u)+(7*q)*(u*u)+(14+q*11+q*q*12)*(u*u) by ring]
  omega

theorem final_fee {α time : ℝ} (hα : 2≤α) (hu : 0<u)
    (hp : p≤u) (hk : k≤u) (hw : w≤u) :
    time*(u:ℝ)^α + (inputTicks q p k w+2+PlaneRect.rectCost q p w:ℕ) ≤
      (time+(68+25*q+12*q*q:ℕ))*(u:ℝ)^α := by
  have z : (inputTicks q p k w+2+PlaneRect.rectCost q p w:ℕ) ≤ (68+25*q+12*q*q)*(u*u) :=
    overhead_bound hu hp hk hw
  have h : ((u:ℕ):ℝ)*u≤(u:ℝ)^α := by
    have one : 1≤(u:ℝ) := by exact_mod_cast hu
    have A := Real.rpow_le_rpow_of_exponent_le one hα
    simpa only [Real.rpow_two,pow_two] using A
  have z' : ((inputTicks q p k w+2+PlaneRect.rectCost q p w:ℕ):ℝ) ≤
      ((68+25*q+12*q*q:ℕ):ℝ)*((u:ℝ)*u) := by exact_mod_cast z
  have t := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (68+25*q+12*q*q))
  rw [add_mul]
  exact add_le_add (le_refl _) (z'.trans t)
end WMI.Packed.Tile
