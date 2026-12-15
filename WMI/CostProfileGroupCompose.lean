import WMI.CostProfileGroupPost

/-! Separate physical operand lowering and packed product contracts.
The product contract can be supplied by the actual recursive circuit
implementation, while the remaining lowerer is responsible for reading
the chosen rows and the persistent small factor. -/
namespace WMI.Cost.ProfileDriver.Groups

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order WMI.Contract
variable {F : Type} [Field F] {b q H i h off rem cap N deg base span lease : ℕ} {g : Layout}

structure Operands (e : F ≃ Fin q) (g : Layout) (h off cols N deg base span lease : ℕ)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (Y : Matrix (Fin (height h)) (Fin g.columns) F) (s : State b) where
  bank : Word b
  alphabet : ℕ
  X : ℕ
  Z : ℕ
  inner : ℕ
  U : Fin b → Matrix (Fin (height h)) (Fin inner) F
  V : Fin b → Matrix (Fin inner) (Fin cols) F
  args : Call.Args s bank alphabet (height h) X Z (height h) inner cols
  bankLow : base≤bank.val
  bankHigh : bank.val+lease≤base+span
  bound : bank.val≤(N+2)^deg
  alphaBound : alphabet≤(N+2)^deg
  leftBound : X+height h*inner≤alphabet
  rightBound : Z+inner*cols≤alphabet
  innerBound : inner≤height h
  left : ∀ lane : Fin b, lane.val<g.lanes → Call.InMatrix e s bank lane X (U lane)
  right : ∀ lane : Fin b, lane.val<g.lanes → Call.InMatrix e s bank lane Z (V lane)
  law : targetLaw g h off cols inner M Y U V

def PrepareGroup (e : F ≃ Fin q) (g : Layout) (h cap N deg base span lease fee : ℕ)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (P : State b → Prop) (cmd : Cmd) :=
  ∀ {s off rem}, Setup s off rem cap g.packets (lastLanes g) g.lanes →
    off+rem=g.packets → 0<rem → P s →
    ∃ t n, Exec cmd s n t ∧ n≤fee ∧ Protected s t ∧ Load.Outside s t base span ∧
      Nonempty (Operands e g h off (min rem cap) N deg base span lease M Y t)

def MultiplyGroup (e : F ≃ Fin q) (g : Layout) (h cap N deg base span lease fee : ℕ)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (Y : Matrix (Fin (height h)) (Fin g.columns) F) (cmd : Cmd) :=
  ∀ {s : State b} {off rem : ℕ} (I : Operands e g h off (min rem cap) N deg base span lease M Y s),
    ∃ t n ptr step, Exec cmd s n t ∧ n≤fee ∧
      Call.Product e s t I.bank lease I.X I.Z (height h) I.inner (min rem cap) ptr step

def tariff (q : ℕ) := 65+10*q+12*q*q

omit [Field F] in
theorem tile_fee (e : F ≃ Fin q) {z cols : ℕ} (hz : 0 < z) (hc : 0 < cols) :
    15+Tile.subTailTicks e z cols≤tariff q*(z*cols) := by
  have mm : z≤z*cols := Nat.le_mul_of_pos_right _ hc
  have mo : 1≤z*cols := hz.trans_le mm
  have w₁ := Nat.mul_le_mul_left (24+6*q) mm
  have w₂ := Nat.mul_le_mul_left 27 mo
  unfold tariff Tile.subTailTicks Tile.rectTicks Tile.lineTicks Tape.cost
  simp only [Image.codec_len,WMI.TensorPrune.TailRows.ticks]
  nlinarith

theorem group_compose {bits p0 src p d work cap prepFee mulFee postFee : ℕ} {W : Word b → Prop}
    (e : F ≃ Fin q) (C : AnyAllocation e g b bits p0 H)
    (J : PlacedValid g b q p0 H i (h+1) p d src W) (R : ResidualRoom g b q H work)
    (hP : g.packets=Rows.parts g.columns g.lanes) (hn : 0 < g.columns) (hL : 0 < g.lanes)
    (hc : 0 < cap)
    (hBase : workAt g q H≤base) (hSpan : base+span≤workAt g q H+work)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (P : State b → Prop)
    (ctx : ∀ {s}, P s → Header g s ∧ Addresses s g q H i h src ∧ Resident e s g i src M)
    (persist : ∀ {s t off len}, P s → Protected s t → off+len≤g.packets →
      Footprint s t g q H i h off len base span → P t)
    (prep mul : Cmd)
    (LP : PrepareGroup e g h cap N deg base span lease prepFee M Y P prep)
    (LM : MultiplyGroup (b:=b) e g h cap N deg base span lease mulFee M Y mul)
    (hPost : 15+Tile.subTailTicks e (height h) cap≤postFee) :
    Kernel e g H i h cap (lastLanes g) work (prepFee+mulFee+postFee) Y P
      (.seq prep (.seq mul (Tile.post e))) := by
  intro s off rem G htot hrem P₀
  obtain ⟨u,a,ha,hA,Pu,Mu,⟨I⟩⟩ := LP G htot hrem P₀
  have uf : Footprint s u g q H i h off (min rem cap) base span := fun a _ hw => Mu a hw
  have capFit : off+min rem cap≤g.packets := by omega
  have P₁ := persist P₀ Pu capFit uf
  obtain ⟨hdr,addr,res⟩ := ctx P₁
  obtain ⟨v,k,ptr,step,he,hK,prod⟩ := LM I
  obtain ⟨t,ht,Pt,Tf,strip⟩ := post_product e C J R hdr addr (Pu.setup G)
    hP hn hL htot (lt_min hrem hc) (hBase.trans I.bankLow) (I.bankHigh.trans hSpan)
    M Y I.U I.V res I.left I.right I.law prod
  have Tbox : Footprint u t g q H i h off (min rem cap) base span :=
    fun a hA hW => Tf a hA (by have := I.bankLow;have := I.bankHigh;omega)
  have tframe := uf.trans Tbox
  have tprot := Pu.trans Pt
  have hpost : 15+Tile.subTailTicks e (height h) (min rem cap)≤postFee := by
    apply le_trans _ hPost
    unfold Tile.subTailTicks Tile.rectTicks Tile.lineTicks
    gcongr
    exact min_le_right rem cap
  exact ⟨t,_,.seq ha (.seq he ht),by omega,tprot.setup G,persist P₀ tprot capFit tframe,
    tframe.outer hBase hSpan,strip⟩

/-- Specialization to the real native matrix-multiplication code. The
operand preparer does not need to compute the product, and the product
does not receive any semantic oracles for operand entries. -/
theorem family_mul {C : ℕ} {α : ℝ}
    (e : F ≃ Fin q)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (K : Call.Family e deg (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) α) :
    ∃ cmd cw space time, 0<cw ∧ 0<time ∧
      (∀ z : Reg, 160≤z.val → z≠254 → Rows.saves z cmd=true) ∧
      ∀ fee : ℕ, wordBits cw N≤b → height h≤N+2 →
        time*(height h:ℝ)^α≤(fee:ℝ) →
        MultiplyGroup (b:=b) e g h ((height h)^C) N deg base span ((N+2)^space) fee M Y cmd := by
  obtain ⟨cmd,cw,space,time,hcw,ht,save,run⟩ := K
  refine ⟨cmd,cw,space,time,hcw,ht,save,?_⟩
  intro fee hw hN hfee s off rem I
  have Zp : 0<height h := by rw [height_eq];exact Nat.two_pow_pos h
  have shape : height h≤height h ∧ I.inner≤height h ∧
      min rem ((height h)^C) ≤ (height h)^C :=
    ⟨le_rfl,I.innerBound,min_le_right _ _⟩
  obtain ⟨t,k,ptr,step,he,_,hk,P⟩ :=
    (run N b (height h) I.alphabet I.X I.Z (height h) I.inner (min rem ((height h)^C))
      hw Zp hN I.alphaBound I.leftBound I.rightBound shape).2 s I.bank I.args I.bound
  have z : ((k+1:ℕ):ℝ)≤(fee:ℝ) := hk.trans hfee
  have z' : k+1≤fee := by exact_mod_cast z
  exact ⟨t,k,ptr,step,he,by omega,P⟩

end WMI.Cost.ProfileDriver.Groups

