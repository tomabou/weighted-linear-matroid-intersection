import WMI.PivotTwinVBank

/-! One chronological issue including the auxiliary Vᵀ slab. The established
pivot and eager flush execute unchanged first. Only the just-appended
factor bit planes are synchronized afterwards. -/
namespace WMI.PivotCache.TwinDual.VBank
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book Pins PairAt Guarded)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] {b q r n H g h p a : ℕ} {s t : State b}
  {e : F ≃ Fin q} {B : Book F r n} {η : ℝ} {P : Engines e η g h}
  {hb : 2^H≤b} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {x : Bool}

def step (P : Engines e η g h) (x : Bool) :=
  Cmd.seq (TwinDual.issue P 8 x) (.seq (place P x) (ReverseV.maybe q (side g h x)))

def stepFee (P : Engines e η g h) (r n : ℕ) (x : Bool) :=
  portFee P+ReverseV.afterBill q (side g h x) (cols r n)

private theorem ownsBelow {z : ℕ} (R : Room P (Z P r n H perm) H b)
    (ha : Own P (Z P r n H perm) H x z) : z<stop (Z P r n H perm) q H := by
  rcases ha with l|l|l|l
  · exact l.2.trans_le ((R.old.range x false).trans ((R.bankOrder false).trans (R.bankStop false)))
  · exact l.2.trans_le (R.bankStop x)
  · exact l.2.trans_le (R.revStop x)
  · exact l.2.trans_le ((R.bankOrder false).trans (R.bankStop false))

theorem axes_keep (I : Present P (Z P r n H perm) B s H hb)
    (fr : ∀ a : Word b, a.val<stop (Z P r n H perm) q H → t.mem a=s.mem a) :
    Present P (Z P r n H perm) B t H hb := by
  let R := I.room
  have fit := R.fit
  have low : 1<start g h n false := R.old.header.trans_le ((Nat.le_add_right _ _).trans (R.old.low false))
  have space : start g h n false≤stop (Z P r n H perm) q H := (R.bankOrder false).trans (R.bankStop false)
  have z₀ := fr (word b 0) (by rw [word_exact (by omega)];omega)
  have z₁ := fr (word b 1) (by rw [word_exact (by omega)];omega)
  refine ⟨R,z₀.trans I.rows,z₁.trans I.cols,?_,fun x => R.one_mem (I.one x) (fun a ha=>fr a (ownsBelow R ha))⟩
  intro y
  have h := (R.keyhigh).trans space
  have q₀ : (Z P r n H perm).keys+(if y then 2 else 0)<stop (Z P r n H perm) q H :=
    by cases y <;> simp <;> omega
  have q₁ : (Z P r n H perm).keys+(if y then 2 else 0)+1<stop (Z P r n H perm) q H :=
    by cases y <;> simp <;> omega
  exact ⟨(fr _ (by rw [word_exact (q₀.trans_le fit)];exact q₀)).trans (I.keys y).1,
    (fr _ (by rw [word_exact (q₁.trans_le fit)];exact q₁)).trans (I.keys y).2⟩

omit [Field F] in
private theorem factor_keep {D : Cache F r (cols r n)} {base : ℕ}
    (I : ReverseV.Image e D s base H hb) (hl : D.history.length≤r+1)
    (hf : base+(cols r n)*ReverseV.stride r q H≤2^b)
    (frame : ∀ a : Word b, base≤a.val → a.val<base+(cols r n)*ReverseV.stride r q H → t.mem a=s.mem a) :
    ReverseV.Image e D t base H hb := by
  intro j i x
  rw [hit,RowMajor.slot_word]
  have p := ReverseV.slot_bound (q:=q) (H:=H) (show j.val≤r by have := j.isLt;omega)
  have step := Nat.mul_le_mul_right (ReverseV.stride r q H) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at step
  have hz := (e x).isLt
  have h : base+i.val*ReverseV.stride r q H+(j.val/(2^H))*q+(e x).val<
      base+(cols r n)*ReverseV.stride r q H := by omega
  rw [frame _ (by rw [word_exact (h.trans_le hf)];omega) (by rw [word_exact (h.trans_le hf)];exact h)]
  simpa only [hit,RowMajor.slot_word] using I j i x

def Frame (P : Engines e η g h) (r n H : ℕ) (perm : Bool → Fin (cols r n) ≃ Fin (cols r n))
    (x : Bool) (s t : State b) : Prop :=
  ∀ a : Word b, Off (SlotsInit.index x r n) (SlotsInit.inv x r n+cols r n) a.val →
    Off (start g h n x) (bankEnd P r n H x) a.val →
    Off ((Z P r n H perm).data x).scan (endReverse ((Z P r n H perm).data x) q H) a.val →
    Off (addr P n x) (addr P n x+PlaceFixed.slabWidth q n) a.val → t.mem a=s.mem a

theorem step_exec {i : Fin r} {j : Fin (n+r)} (I : Live P B s H hb perm) (width : P.Fits n b)
    (sl : B.slack) (K : Pins s r n p a) (pair : PairAt s p x i j) (hL : 2^H≤n+2)
    (memFit : P.cell n≤2^b) (text : (step P x).span<2^b) :
    ∃ t k v, Exec (step P x) s
        (8+24+(changeBill P (Z P r n H perm) H x B j+k)+(portFee P+v)) t ∧
      ReverseEager.Receipt q (side g h x) r (cols r n) H (B.cache x).history.length (P.D x) η k ∧
      v≤ReverseV.afterBill q (side g h x) (cols r n) ∧
      Live P (B.advance x i j) t H hb perm ∧ (B.advance x i j).slack ∧
      Frame P r n H perm x s t ∧ Pins t r n p a ∧ Guarded s t := by
  let R := I.axes.room
  let C := CrossBlock.permute (perm x) (B.cache x)
  let O := CrossBlock.relabel (perm x) ((B.cache x).prepare i ((B.layout x).free j))
  let T := B.advance x i j
  let base := addr P n x
  let ds := ReverseV.stride r q H
  have codeFit := text
  simp only [step,Cmd.span] at codeFit
  obtain ⟨u,k,go,receipt,P₁,sl₁,frame,p₁,g₁⟩ := TwinDual.issue_exec I.axes width sl K (PlaceFixed.key_slot P perm) pair (by omega)
  obtain ⟨v,pl,vm,Hport,controls⟩ := place_exec (x:=x) P₁
  have V := present_mem P₁ vm
  have hafter : CrossBlock.permute (perm x) (T.cache x)=Bank.afterLimit (C.push O) := by
    have hh : T.cache x=Bank.afterLimit ((B.cache x).push ((B.cache x).prepare i ((B.layout x).free j))) := by
      simp only [T,Book.advance,Book.limit_count,Book.exchange,Book.put,Function.update_self]
    rw [hh,← Bank.afterLimit_permute,CrossBlock.permute_push]
  have low : stop (Z P r n H perm) q H≤base := after R hL x
  have oldLen (x : Bool) : (CrossBlock.permute (perm x) (B.cache x)).history.length≤r := by
    rw [CrossBlock.permute_length]
    have t := sl x
    unfold blockSize at t
    have c := Nat.sqrt_le_self r
    omega
  have kfit : C.history.length≤r := oldLen x
  have slotfit := ReverseV.slot_bound (q:=q) (H:=H) kfit
  have Dfit : base+C.history.length/(2^H)*q+(cols r n)*ds≤2^b := by
    have h := slab_guard R x memFit
    change base+(cols r n+1)*ds≤2^b at h
    rw [Nat.succ_mul] at h
    change (C.history.length/(2^H))*q+q≤ds at slotfit
    omega
  have F₀ : ∀ y, ReverseV.Image e (CrossBlock.permute (perm y) (B.cache y)) v (addr P n y) H hb := by
    intro y
    have h := slab_guard R y memFit
    exact factor_keep (I.factor y) ((oldLen y).trans (Nat.le_succ _))
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans h)
      (fun z z₀ _ => (congrFun vm z).trans (protected_high R frame z ((after R hL y).trans z₀)))
  have s₁ : Bank.Suspended e (Bank.afterLimit (C.push O)) v (Nat.two_pow_pos H) hb (side g h x) n := by
    rw [← hafter]
    exact (V.one x).packed
  have h₀ := (R.planes x)
  have hN : cols r n<2^b := (Nat.le_add_right _ _).trans_lt h₀.xyy
  have hR : r+2^H<2^b := h₀.xyz
  have bound : Bank.top (Bank.raw (side g h x) n) q r (cols r n) (2^H)≤base :=
    (Nat.le_add_right _ _).trans ((R.bankStop x).trans low)
  obtain ⟨t,clock,run,_,bill,_,exactV,cc,fr⟩ :=
    ReverseV.maybe_exec s₁ V.cols Hport (by have := R.rfit;omega) hR kfit (F₀ x) hN bound Dfit (by omega)
  have under (z : Word b) (hz : z.val<stop (Z P r n H perm) q H) : t.mem z=v.mem z :=
    fr z (fun i _ => Or.inl (by omega))
  have high : base+(cols r n+1)*ds≤base+PlaceFixed.slabWidth q n := by
    apply Nat.add_le_add_left
    exact PlaceFixed.vTranspose_guard_fits R.old
  have above (z : Word b) (hz : base+PlaceFixed.slabWidth q n≤z.val) : t.mem z=v.mem z := by
    apply fr z
    intro i hi
    apply Or.inr
    have h := Nat.mul_le_mul_right ds (show i+1≤cols r n by omega)
    rw [Nat.succ_mul] at h
    rw [Nat.succ_mul] at high
    change (C.history.length/(2^H))*q+q≤ds at slotfit
    change base+C.history.length/(2^H)*q+i*ds+q≤z.val
    omega
  have VV : Live P T t H hb perm := by
    refine ⟨axes_keep V under,?_⟩
    intro y
    by_cases same : y=x
    · subst y
      rw [hafter]
      exact exactV
    · rw [Book.untouched B same i j]
      have h := slab_guard R y memFit
      refine factor_keep (F₀ y) ((oldLen y).trans (Nat.le_succ _))
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans h) ?_
      intro z z₀ z₁
      cases x <;> cases y
      · contradiction
      · apply above z
        simp only [base,addr,slot,PlaceFixed.slabBase] at z₀ ⊢
        simp at z₀ ⊢
        omega
      · apply fr z
        intro i _
        apply Or.inl
        have h : (cols r n)*ReverseV.stride r q H≤PlaceFixed.slabWidth q n :=
          PlaceFixed.vTranspose_fits R.old
        have sep : addr P n false+(cols r n)*ReverseV.stride r q H≤addr P n true := by
          unfold addr PlaceFixed.slabBase slot
          simp
          omega
        change z.val<addr P n true+C.history.length/(2^H)*q+i*ds
        exact z₁.trans_le (sep.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      · contradiction
  obtain ⟨p₂,g₂⟩ := p₁.controls controls
  obtain ⟨p₃,g₃⟩ := p₂.controls cc
  refine ⟨t,k,clock,.seq go (.seq pl run),receipt,bill,VV,sl₁,?_,p₃,(g₁.trans g₂).trans g₃⟩
  intro z h₀ h₁ h₂ h₃
  have vz := congrFun vm z
  have last : t.mem z=v.mem z := h₃.elim
    (fun ha => fr z (fun i _ => Or.inl (by omega))) (above z)
  exact last.trans (vz.trans (frame z h₀ h₁ h₂))

end WMI.PivotCache.TwinDual.VBank
