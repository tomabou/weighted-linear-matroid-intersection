import WMI.PackedTileRoom
import WMI.SearchDisplaced

/-! Spilled outer geometry, original-N inner lease and logarithmic word
selection for the native padded multipler. The displacement is polynomial
in the original N but not folded into a larger numerical problem. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Contract WMI.PivotCache WMI.Packed.Walk
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {q N g p k w X Y bank b off core shift : ℕ}
  {e : F ≃ Fin q}

structure WholeInput (N g p k w bank X Y : ℕ) : Prop where
  rows : p≤(N+2)^g
  inner : k≤(N+2)^g
  cols : w≤(N+2)^g
  bankFit : bank≤(N+2)^g
  left : X+p*k≤bank
  right : Y+k*w≤bank

/-- Each extra exponent depends only on the fixed field alphabet and
the polynomial bound on original dimensions, not the actual matrices. -/
def extentDegree (q g : ℕ) := 2*g+q+7
def tileExponent (q g core : ℕ) := max (extentDegree q g) core
def resultExponent (q g core : ℕ) := tileExponent q g core+1
def displacedDegree (q g shift : ℕ) := max (extentDegree q g) shift+1

def placementDegree (q g core shift : ℕ) :=
  max (resultExponent q g core) shift+1

theorem wordScale (N q g core shift : ℕ) (P : Program) (cw : ℕ) :
    wordBits (cw+RankOne.factor q (placementDegree q g core shift) P) N =
      (cw+RankOne.factor q (placementDegree q g core shift) P)*(Nat.log2 (N+2)+1) := rfl

private theorem count_saves : Spill.regs.length≤117 := by
  unfold Spill.regs
  exact List.length_filter_le _ _ |>.trans (by simp)

private theorem positive_base (N g : ℕ) : 0<(N+2)^g :=
  Nat.pow_pos (by omega)

private theorem exp_excess (N q g : ℕ) :
    128*((N+2)^g*((N+2)^g))*(q+1) ≤ (N+2)^(extentDegree q g) := by
  have hk : q+1≤2^q := Nat.lt_two_pow_self
  have h128 : 128≤(N+2)^7 := Nat.pow_le_pow_left (by omega : 2≤N+2) 7
  have hq := hk.trans (Nat.pow_le_pow_left (by omega : 2≤N+2) q)
  calc
    _ ≤ (N+2)^7*((N+2)^g*((N+2)^g))*((N+2)^q) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h128) hq
    _ = _ := by
      unfold extentDegree
      rw [← Nat.pow_add,← Nat.pow_add,←Nat.pow_add]
      congr 1
      omega

theorem prefix_fit (D : WholeInput N g p k w bank X Y) :
    bank*q+(p+1)*w*q+Spill.regs.length+q≤(N+2)^(extentDegree q g) := by
  let B := (N+2)^g
  have hB : 0<B := positive_base N g
  have h₀ : B≤B*B := Nat.le_mul_of_pos_right _ hB
  have h₁ : 1≤B*B := Nat.mul_pos hB hB
  have h₂ : p+1≤2*B := by have := D.rows;omega
  have A := Nat.mul_le_mul_right q (Nat.mul_le_mul h₂ D.cols)
  have C : bank*q≤B*B*q := Nat.mul_le_mul_right q (D.bankFit.trans h₀)
  have Q : q≤B*B*q := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right q h₁
  have RS : Spill.regs.length≤117*(B*B) := count_saves.trans (Nat.le_mul_of_pos_right _ h₁)
  rw [show 2*B*B*q=2*(B*B*q) by ring] at A
  change _≤(N+2)^(extentDegree q g)
  refine (le_trans ?_ (exp_excess N q g))
  change _≤128*(B*B)*(q+1)
  rw [show 128*(B*B)*(q+1)=128*(B*B*q)+128*(B*B) by ring]
  omega

theorem matrices_fit (D : WholeInput N g p k w bank X Y) :
    (p*k+k*w)*q≤(N+2)^(extentDegree q g) := by
  let B := (N+2)^g
  have A := Nat.mul_le_mul D.rows D.inner
  have W := Nat.mul_le_mul D.inner D.cols
  have H := Nat.mul_le_mul_right q (Nat.add_le_add A W)
  change _≤(B*B+B*B)*q at H
  refine H.trans (le_trans ?_ (exp_excess N q g))
  change (B*B+B*B)*q≤128*(B*B)*(q+1)
  rw [show (B*B+B*B)*q=2*(B*B*q) by ring,
      show 128*(B*B)*(q+1)=128*(B*B*q)+128*(B*B) by ring]
  omega

private theorem bound_square (N q g : ℕ) :
    (N+2)^g≤(N+2)^(extentDegree q g) ∧
    (((N+2)^g)+1)*(((N+2)^g)+1)≤(N+2)^(extentDegree q g) ∧
    (((N+2)^g)+1)*(q+1)≤(N+2)^(extentDegree q g) := by
  let B := (N+2)^g
  have hB : 0<B := positive_base N g
  have h₀ : B≤B*B := Nat.le_mul_of_pos_right _ hB
  have h₁ : 1≤B*B := Nat.mul_pos hB hB
  have h₂ : B+1≤2*B := by omega
  have h := exp_excess N q g
  refine ⟨h₀.trans (le_trans ?_ h), (Nat.mul_le_mul h₂ h₂).trans (le_trans ?_ h),?_⟩
  · change B*B≤128*(B*B)*(q+1)
    rw [show 128*(B*B)*(q+1)=128*(B*B*q)+128*(B*B) by ring]
    omega
  · change 2*B*(2*B)≤128*(B*B)*(q+1)
    rw [show 2*B*(2*B)=4*(B*B) by ring,
      show 128*(B*B)*(q+1)=128*(B*B*q)+128*(B*B) by ring]
    omega
  · have L := Nat.mul_le_mul_right (q+1) (h₂.trans (Nat.mul_le_mul_left 2 h₀))
    refine L.trans (le_trans ?_ h)
    exact Nat.mul_le_mul_right (q+1) (Nat.mul_le_mul_right (B*B) (by decide))

private theorem sq_word {z : ℕ} (H : z≤(N+2)^g) (hf : (N+2)^(extentDegree q g)<2^b) :
    z<2^b ∧ z*q<2^b ∧ (z+1)*(z+1)<2^b := by
  have h := bound_square N q g
  exact ⟨H.trans_lt (h.1.trans_lt hf),
    (Nat.mul_le_mul (H.trans (Nat.le_succ _)) (Nat.le_succ _)).trans_lt (h.2.2.trans_lt hf),
    (Nat.mul_le_mul (Nat.succ_le_succ H) (Nat.succ_le_succ H)).trans_lt (h.2.1.trans_lt hf)⟩

private theorem powers_add (N r z : ℕ) :
    (N+2)^r+(N+2)^z≤(N+2)^(max r z+1) := by
  have lo := Nat.pow_le_pow_right (by omega : 0<N+2) (le_max_left r z)
  have hi := Nat.pow_le_pow_right (by omega : 0<N+2) (le_max_right r z)
  have h := Nat.add_le_add lo hi
  rw [Nat.pow_succ]
  rw [← Nat.mul_two] at h
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

theorem displaced_fit (D : WholeInput N g p k w bank X Y) (hoff : off≤(N+2)^shift) :
    Spill.leaseBase off bank p w q≤(N+2)^(displacedDegree q g shift) := by
  have P := prefix_fit (q:=q) D
  have eq : Spill.leaseBase off bank p w q=off+(bank*q+(p+1)*w*q+Spill.regs.length+q) := by
    unfold Spill.leaseBase Spill.tempBase Spill.archiveBase Spill.resultBase
    omega
  rw [eq]
  exact (Nat.add_le_add hoff P).trans (by unfold displacedDegree;rw [max_comm]; exact powers_add _ _ _)

theorem result_lease (D : WholeInput N g p k w bank X Y) :
    Spill.leaseBase off bank p w q+(N+2)^(tileExponent q g core)≤
      off+(N+2)^(resultExponent q g core) := by
  let s := tileExponent q g core
  have P : (N+2)^(extentDegree q g)≤(N+2)^s :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have H := (prefix_fit (q:=q) D).trans P
  have f : (N+2)^s+(N+2)^s≤(N+2)^(s+1) := by
    rw [Nat.pow_succ,←Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold Spill.leaseBase Spill.tempBase Spill.archiveBase Spill.resultBase
  change off+bank*q+(p+1)*w*q+Spill.regs.length+q+(N+2)^s≤off+(N+2)^(s+1)
  omega

structure Placed (b q N p k w bank X Y off ge ce : ℕ) : Prop where
  room : WholeRoom b q p k w (off+X*q) (off+Y*q) (Spill.resultBase off bank q)
    (Spill.tempBase off bank p w q) (Spill.leaseBase off bank p w q) ((N+2)^(tileExponent q ge ce))
  width : 0<b
  countFit : p*w<2^b
  squareFit : (cap p w+1)*(cap p w+1)<2^b
  leftStrideFit : k*q<2^b
  rightStrideFit : w*q<2^b
  outerFit : off+(N+2)^(resultExponent q ge ce)<2^b
  placedResult : Spill.resultBase off bank q+p*(w*q)≤off+(N+2)^(resultExponent q ge ce)

theorem word_room (D : WholeInput N g p k w bank X Y) (hq : 0<q)
    (hoff : off≤(N+2)^shift)
    (hf : (N+2)^(placementDegree q g core shift)<2^b) :
    Placed b q N p k w bank X Y off g core := by
  let sp := tileExponent q g core
  let spOut := resultExponent q g core
  have f : (N+2)^(extentDegree q g)<2^b := by
    apply (Nat.pow_le_pow_right (by omega) _).trans_lt hf
    unfold placementDegree resultExponent tileExponent
    have h₀ := le_max_left (extentDegree q g) core
    have h₁ := le_max_left (max (extentDegree q g) core+1) shift
    omega
  have hk := sq_word D.inner f
  have hp := sq_word D.rows f
  have hw := sq_word D.cols f
  have F : off+(N+2)^spOut<2^b :=
    ((Nat.add_le_add_right hoff _).trans (by unfold placementDegree;rw [max_comm];exact powers_add N shift spOut)).trans_lt hf
  have L := result_lease (off:=off) (core:=core) (q:=q) D
  have q' : q<2^b := by
    have h := (bound_square N q g).2.2
    have l : q≤((N+2)^g+1)*(q+1) := by
      apply (Nat.le_succ q).trans
      simpa only [Nat.succ_eq_add_one] using Nat.le_mul_of_pos_left (q+1) (Nat.succ_pos ((N+2)^g))
    exact (l.trans h).trans_lt f
  have one : 1<2^b := by have := hp.2.2; nlinarith
  have wb : 0<b := by by_contra! he; interval_cases b; simp at one
  have ls : off+X*q+p*k*q≤Spill.resultBase off bank q := by
    unfold Spill.resultBase
    have h := Nat.mul_le_mul_right q D.left
    rw [Nat.add_mul] at h
    omega
  have rs : off+Y*q+k*w*q≤Spill.resultBase off bank q := by
    unfold Spill.resultBase
    have h := Nat.mul_le_mul_right q D.right
    rw [Nat.add_mul] at h
    omega
  have room : WholeRoom b q p k w (off+X*q) (off+Y*q) (Spill.resultBase off bank q)
      (Spill.tempBase off bank p w q) (Spill.leaseBase off bank p w q) ((N+2)^sp) := by
    refine ⟨hq,q',hp.1,hk.1,hw.1,ls,rs,?_,le_rfl,?_,L.trans_lt F⟩
    · unfold Spill.tempBase Spill.archiveBase
      omega
    · exact (matrices_fit D).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  refine ⟨room,wb,?_,?_,hk.2.1,hw.2.1,F,?_⟩
  · exact (Nat.mul_le_mul (D.rows.trans (Nat.le_succ _)) (D.cols.trans (Nat.le_succ _))).trans_lt
      ((bound_square N q g).2.1.trans_lt f)
  · have U : cap p w≤(N+2)^g := (min_le_left _ _).trans D.rows
    exact (sq_word U f).2.2
  · refine (le_trans ?_ L)
    unfold Spill.leaseBase Spill.tempBase Spill.archiveBase
    rw [Nat.succ_mul,Nat.add_mul,show p*(w*q)=p*w*q by ring]
    omega

theorem choose_words (P : Program) (D : WholeInput N g p k w bank X Y) (hq : 0<q)
    (hoff : off≤(N+2)^shift)
    (hb : wordBits (cw+RankOne.factor q (placementDegree q g core shift) P) N≤b) :
    wordBits cw N≤b ∧ legalCode b P ∧ Placed b q N p k w bank X Y off g core := by
  let d := placementDegree q g core shift
  have lo : wordBits cw N≤b :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hb
  have hi : wordBits (RankOne.factor q d P) N≤b :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hb
  obtain ⟨legal,_,size⟩ := RankOne.enough q d N P
  have wide := (Nat.pow_le_pow_right (by decide : 0<2) hi)
  have f : (N+2)^d<2^b :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans_lt (size.trans_le wide)
  exact ⟨lo,DriveWidth.legal_up hi legal,word_room D hq hoff f⟩

/-! Connect the displaced thin kernel to the local calling convention.
The workspace enlargement is only a frame strengthening; every kernel
computation still uses its original-N bound. -/
variable {b q p k w N g off core shift : ℕ} {s t : State b} {O : Word b}
  {e : F ≃ Fin q} {α time : ℝ}

def ThinShape (u a d c : ℕ) : Prop :=
  a≤u ∧ d≤Nat.sqrt (u-1)+1 ∧ c≤u

def LocalUnder (e : F ≃ Fin q) (inner : Cmd) (b u tile lease : ℕ) (α time : ℝ) :=
  ∀ {a d c : ℕ} {s : State b}, a≤u → d≤Nat.sqrt (u-1)+1 → c≤u →
    Call.Args s (word b tile) (a*d+d*c) u 0 (a*d) a d c →
    ∃ t n ptr step, Exec inner s n t ∧ ((n+1:ℕ):ℝ)≤time*(u:ℝ)^α ∧
      Call.Product e s t (word b tile) lease 0 (a*d) a d c ptr step

theorem widen_product {lease more X Y a d c ptr step : ℕ}
    (A : Call.Product e s t O lease X Y a d c ptr step) (le : lease≤more)
    (H : O.val+more<2^b) : Call.Product e s t O more X Y a d c ptr step := by
  rcases A with ⟨ptr,step,lo,cols,up,_,pf,wf,qf,reg,fr,V⟩
  exact ⟨ptr,step,lo,cols,up.trans (Nat.add_le_add_left le _),H,pf,wf,qf,reg,
    (fun a h => fr a (h.imp id (fun hx => (Nat.add_le_add_left le _).trans hx))), V⟩

theorem tile_bank {u a d c : ℕ} (H : ThinShape u a d c) (hu : 0<u) (hN : u≤N+2) :
    a*d+d*c≤(N+2)^3 := by
  have hd : d≤u := H.2.1.trans (by have l := Nat.sqrt_le_self (u-1);omega)
  have jl := Nat.mul_le_mul (H.1.trans hN) (hd.trans hN)
  have jr := Nat.mul_le_mul (hd.trans hN) (H.2.2.trans hN)
  calc
    _ ≤ (N+2)*(N+2)+(N+2)*(N+2) := Nat.add_le_add jl jr
    _ = (N+2)^2*2 := by ring
    _ ≤ _ := by rw [show (3:ℕ)=2+1 by rfl,pow_add,pow_one];exact Nat.mul_le_mul_left _ (by omega)

def Routed (e : F ≃ Fin q) (g : ℕ) (α : ℝ) : Prop :=
  ∃ (inner : Cmd) (core : ℕ) (time : ℝ), 0<time ∧ PanelKernel.High inner ∧
    ∀ shift : ℕ, ∃ cw : ℕ, 0<cw ∧ ∀ (P : Program) (N b p k w bank X Y off : ℕ),
      WholeInput N g p k w bank X Y →
      off≤(N+2)^shift →
      wordBits (cw+RankOne.factor q (placementDegree q g core shift) P) N≤b →
      legalCode b P ∧ Placed b q N p k w bank X Y off g core ∧
      (0<cap p w → cap p w≤N+2 →
        LocalUnder e inner b (cap p w) (Spill.leaseBase off bank p w q)
          ((N+2)^(tileExponent q g core)) α time)

/-- Select the uniform local family, exact polynomial memory bounds and
one logarithmic word constant for the whole native program. -/
theorem route (H : Call.Displaced.Family e 3 ThinShape α) : Routed e g α := by
  obtain ⟨inner,core,time,ht,high,C⟩ := H
  refine ⟨inner,core,time,ht,high,?_⟩
  intro shift
  obtain ⟨cw,hc,K⟩ := C (displacedDegree q g shift)
  refine ⟨cw,hc,?_⟩
  intro P N b p k w bank X Y off D hoff hb
  have hq : 0<q := Nat.zero_lt_of_lt (e 0).isLt
  obtain ⟨hword,legal,place⟩ := choose_words P D hq hoff hb
  refine ⟨legal,place,?_⟩
  intro hu hN a d c state hpa hda hcw ABI
  let tile := Spill.leaseBase off bank p w q
  have tileFit : tile<2^b := (Nat.le_add_right _ _).trans_lt place.room.space
  have Eq : (word b tile).val=tile := word_exact tileFit
  have bound : (word b tile).val≤(N+2)^(displacedDegree q g shift) := by
    rw [Eq]
    exact displaced_fit D hoff
  have shape : ThinShape (cap p w) a d c := ⟨hpa,hda,hcw⟩
  have bank' := tile_bank shape hu hN
  obtain ⟨_,run⟩ := K N b (cap p w) (a*d+d*c) 0 (a*d) a d c hword hu hN bank'
    (by omega) le_rfl shape
  obtain ⟨t,n,ptr,step,E,_,fee,Q⟩ := run state (word b tile) ABI bound
  have le : (N+2)^core≤(N+2)^(tileExponent q g core) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have room : (word b tile).val+(N+2)^(tileExponent q g core)<2^b := by
    rw [Eq]
    exact place.room.space
  exact ⟨t,n,ptr,step,E,fee,widen_product Q le room⟩

theorem accelerated_route (e : F ≃ Fin q) (g : ℕ) {ε : ℝ} (he : 0<ε) :
    Routed e g (2+ε/2) :=
  route ((Call.Displaced.accelerated e 3 he).1)

theorem product_of_trace {b q N g core p k w bank X Y : ℕ} {s t : State b}
    {O : Word b} {e : F ≃ Fin q}
    (G : Placed b q N p k w bank X Y O.val g core)
    (ptr : t.reg 149=word b (Spill.resultBase O.val bank q))
    (step : t.reg 150=word b (w*q))
    (saved : Call.saved s t)
    (frame : Load.Outside s t O.val ((N+2)^(resultExponent q g core)))
    (result : ∀ (l : Fin b) (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F),
      Call.InMatrix e s O l X A → Call.InMatrix e s O l Y B →
      Call.RowsAt e t l (Spill.resultBase O.val bank q) (w*q) (A*B)) :
    Call.Product e s t O ((N+2)^(resultExponent q g core)) X Y p k w
      (Spill.resultBase O.val bank q) (w*q) :=
  ⟨ptr,step,Nat.le_add_right _ _,le_rfl,G.placedResult,G.outerFit,G.room.pFit,G.room.wFit,G.room.qFit,
    saved,frame,result⟩
end WMI.Packed.Tile
