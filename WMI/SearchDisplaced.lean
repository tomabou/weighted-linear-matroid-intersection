import WMI.PackedDispatch

/-!
# Arbitrary polynomial displacement with a fixed local workspace

This variant of PackedDispatch decouples the address exponent from
the numerical lease. The relocated kernel uses a larger *proof*
parameter for word size alone. Its actual tile dimension, circuit
depth, bank bound, clock and frame refer to the original instance.
A legal address exponent can therefore be selected after the
poly-size arena has been placed in the recursive dispatch table.
-/
namespace WMI.Packed.Call.Displaced
open WMI.RAM WMI.Contract WMI.Packed.Tape WMI.Packed.Form WMI.Packed.Arena
open WMI.Packed.Evaluation WMI.Packed.DriveBoot

variable {F : Type} {b q bank X Y p l w m u a i j k r h g : ℕ} {s t : State b}
    {off : Word b} {enc : F ≃ Fin q} {lane : Fin b}


def Family (e : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (α : ℝ)
    [Field F] : Prop :=
  ∃ (cmd : Cmd) (space : ℕ) (time : ℝ),
    0 < time ∧
    (∀ z : Reg, 160 ≤ z.val → z ≠ 254 → Rows.saves z cmd = true) ∧
    ∀ shift : ℕ, ∃ Cword : ℕ, 0 < Cword ∧
    ∀ N b u bank X Y p l w : ℕ, wordBits Cword N ≤ b →
      0 < u → u ≤ N+2 → bank ≤ (N+2)^g →
      X+p*l ≤ bank → Y+l*w ≤ bank → shape u p l w →
      legalCode b (compile cmd) ∧ ∀ (s : State b) (off : Word b), Args s off bank u X Y p l w →
        off.val ≤ (N+2)^shift →
        ∃ t n ptr step, Exec cmd s n t ∧ RAM.run (compile cmd) (n+1) (word b 0) s = some t ∧
          ((n+1:ℕ):ℝ) ≤ time*(u:ℝ)^α ∧
          Product e s t off ((N+2)^space) X Y p l w ptr step

private theorem bounds {N space : ℕ} (hq : 0 < q) (hoff : off.val ≤ (N+2)^g)
    (hb : bank ≤ (N+2)^g) (ha : 2 ≤ a) (hu : u ≤ N+2)
    (hf : (N+2)^(g+space+a+(1+q+q*q)+3+1) < 2^b) :
    off.val+(N+2)^space < 2^b ∧ a*u ≤ 2^b ∧ off.val+bank*q+q*q ≤ 2^b ∧ q < 2^b := by
  let D := g+space+a+(1+q+q*q)
  have h₀ : (N+2)^D < 2^b := (Nat.pow_le_pow_right (by omega) (by unfold D; omega)).trans_lt hf
  have h₁ : off.val ≤ (N+2)^D := hoff.trans (Nat.pow_le_pow_right (by omega) (by unfold D; omega))
  have h₂ : (N+2)^space ≤ (N+2)^D := Nat.pow_le_pow_right (by omega) (by unfold D; omega)
  have h₃ : (N+2)^D+(N+2)^D ≤ (N+2)^(D+1) := by
    rw [Nat.pow_succ,← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega)
  have h₄ : off.val+bank*q+q*q ≤ (N+2)^D := by
    have hqq : q*q ≤ (N+2)^g*(q*q) := by
      simpa using Nat.mul_le_mul_right (q*q) (Nat.one_le_pow g (N+2) (by omega))
    have hsum := Nat.add_le_add (Nat.add_le_add hoff (Nat.mul_le_mul_right q hb)) hqq
    rw [show (N+2)^g+(N+2)^g*q+(N+2)^g*(q*q) = (N+2)^g*(1+q+q*q) by ring] at hsum
    have h₅ : 1+q+q*q ≤ (N+2)^(1+q+q*q) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
    apply hsum.trans ((Nat.mul_le_mul_left _ h₅).trans _)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by unfold D; omega)
  have hq' : q ≤ q*q := by simpa using Nat.mul_le_mul_left q hq
  exact ⟨((Nat.add_le_add h₁ h₂).trans h₃).trans_lt
      ((Nat.pow_le_pow_right (by omega) (by unfold D; omega)).trans_lt hf),
    (DriveWidth.pow_bound ha hu).trans
      ((Nat.pow_le_pow_right (by omega) (by unfold D; omega)).trans h₀.le),
    h₄.trans h₀.le,by omega⟩

private theorem geometry (hq : 0 < q) (hi : 0 < i) (hj : 0 < j) (hij : i*j ≤ r)
    (hp : p ≤ i^h) (hw : w ≤ j^h) {lease : ℕ}
    (hlim : Guard.limit bank q i j k r h ≤ lease) (hfit : off.val+lease < 2^b) :
    off.val ≤ result off bank q r h ∧ w*q ≤ j^h*q ∧
      result off bank q r h + p*(j^h*q) ≤ off.val+lease ∧ p < 2^b ∧ w < 2^b ∧
      bank*q+q*q ≤ lease := by
  have hroom : physical bank q r h*q ≤ lease := (Nat.le_add_right _ _).trans hlim
  have hM : physical bank q r h ≤ lease := by
    apply le_trans _ hroom
    simpa using Nat.mul_le_mul_left (physical bank q r h) hq
  have hcap : i^h*j^h ≤ r^h := by rw [← mul_pow]; exact Nat.pow_le_pow_left hij h
  have h₁ : i^h ≤ r^h := by
    have H := Nat.mul_le_mul_left (i^h) (Nat.one_le_pow h j hj)
    rw [Nat.mul_one] at H
    exact H.trans hcap
  have h₂ : j^h ≤ r^h := by
    have H := Nat.mul_le_mul_right (j^h) (Nat.one_le_pow h i hi)
    rw [Nat.one_mul] at H
    exact H.trans hcap
  have h₃ : p*j^h ≤ r^h := (Nat.mul_le_mul_right _ hp).trans hcap
  have h₄ : r^h ≤ physical bank q r h := Nat.le_add_left _ _
  refine ⟨Nat.le_add_right _ _,Nat.mul_le_mul_right q hw,?_,by omega,by omega,?_⟩
  · unfold result
    rw [Nat.add_assoc,← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right q (Nat.add_le_add_left h₃ _)).trans hroom) _
  · rw [← Nat.add_mul]
    apply (Nat.mul_le_mul_right q _).trans hroom
    unfold physical Arena.wires temp Arena.output second first
    omega

private theorem timing {α C : ℝ} (hu : 0 < u) (ha : 2 ≤ a) (hd : DepthFits a u h)
    (hα : 1 ≤ α) {n : ℕ} (ht : ((n+1:ℕ):ℝ) ≤ C*(u:ℝ)^α) (q : ℕ) :
    ((precharge q+(n+postcharge h)+1:ℕ):ℝ) ≤ (C+(precharge q:ℝ)+43)*(u:ℝ)^α := by
  have hhu : h ≤ u := by
    by_contra! hh
    exact (hd.2.2 u hh).not_ge (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ha _))
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hs := Real.rpow_le_rpow_of_exponent_le hu' hα
  rw [Real.rpow_one] at hs
  have hh : (h:ℝ) ≤ (u:ℝ)^α := (Nat.cast_le.mpr hhu).trans hs
  have hp := mul_le_mul_of_nonneg_left (hu'.trans hs) (Nat.cast_nonneg (precharge q))
  unfold postcharge
  push_cast at ht ⊢
  linarith

theorem enlarge (N shift g c : ℕ) :
    ∃ M, N+2 ≤ M+2 ∧ (N+2)^shift ≤ M+2 ∧
      (N+2)^g ≤ (M+2)^(g+1) ∧
      wordBits c M ≤ wordBits (c*(shift+1)) N := by
  let M := (N+2)^(shift+1)-2
  have h : N+2≤(N+2)^(shift+1) := Nat.le_self_pow (by omega) _
  have eq : M+2=(N+2)^(shift+1) := Nat.sub_add_cancel (by omega)
  have hi := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=N+2)) (Nat.succ_ne_zero shift)
  rw [← Nat.pow_mul, Nat.mul_comm _ (shift+1), ← eq] at hi
  have bits := (Nat.log2_lt (by omega : M+2≠0)).mpr hi
  refine ⟨M,by omega,?_,?_,?_⟩
  · rw [eq];exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact (Nat.pow_le_pow_left (by omega : N+2 ≤ M+2) g).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · unfold wordBits
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ bits

variable [Field F]

theorem family {shape : ℕ → ℕ → ℕ → ℕ → Prop} {α : ℝ} (hα : 1 ≤ α)
    (origin : Relocate.Family enc (g+1) shape α) : Family enc g shape α := by
  obtain ⟨inner,c,a,i,j,k,r,time,hc,ha,ht,hi,hj,hk,hr,hO,hL,hR,csave,run⟩ := origin
  let cmd := Cmd.seq (prepare enc) (.seq inner (finish a q j r))
  let space := DriveWidth.extra r q+DriveWidth.degree' a r g
  refine ⟨cmd,space,time+(precharge q:ℝ)+43,by positivity,?_,?_⟩
  · intro z hz hn
    exact (Bool.and_eq_true _ _).mpr ⟨prepare_saves enc z (by omega),
      (Bool.and_eq_true _ _).mpr ⟨csave z (by omega) hn,
       finish_saves a q j r z (by omega) (by intro e; subst z; contradiction)
          (by intro e; subst z; contradiction)⟩⟩
  intro shift
  let D := max g shift+space+a+(1+q+q*q)
  let Cword := c*(shift+1)+RankOne.factor q D (compile cmd)
  have hw0 : 0 < Cword := by unfold Cword;positivity
  refine ⟨Cword,hw0,?_⟩
  intro N b u bank X Y p l w hb hu hu' hbank hx hy hshape
  obtain ⟨M,low,offCap,capacity,bits⟩ := enlarge N shift g c
  obtain ⟨hLegal,_,hbig⟩ := RankOne.enough q D N (compile cmd)
  have hw : wordBits (RankOne.factor q D (compile cmd)) N ≤ b :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hb
  have hw' : wordBits c M ≤ b := bits.trans ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hb)
  have legal := DriveWidth.legal_up hw hLegal
  have hfit := hbig.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hq : 0 < q := Nat.zero_lt_of_lt (enc 0).isLt
  refine ⟨legal,?_⟩
  intro s₀ off arg hoff
  obtain ⟨hlease,hfit',hinit,hq'⟩ := bounds (g:=max g shift) (space:=space) hq
    (hoff.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    (hbank.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))) ha hu' hfit
  obtain ⟨t₁,e₁,A,ho,hb₁,hu₁,save₁,frame₁,lit⟩ := prepare_exec enc arg hq' hinit
  obtain ⟨h,t₂,n,depth,hp,_,hw₂,e₂,_,toll,save₂,_,frame₂,mul⟩ :=
    (run M b u bank (bank+(enc 0).val) X Y p l w hw' hu (hu'.trans low) (hbank.trans capacity)
      (Nat.add_lt_add_left (enc 0).isLt _) hx hy hshape).2 t₁ off A ho
      (hoff.trans (offCap.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)))
  obtain ⟨t₃,e₃,hm,save₃,hptr,hstep⟩ := finish_exec j q r
    ((save₂ 137 (by decide) (by decide)).trans hb₁)
    ((save₂ 138 (by decide) (by decide)).trans hu₁)
    ((save₂ 255 (by decide) (by decide)).trans ho) ha hu hfit' depth
  have E : Exec cmd s₀ (precharge q+(n+postcharge h)) t₃ := .seq e₁ (.seq e₂ e₃)
  have hspan := legal.1
  rw [compile_length] at hspan
  let lease := (N+2)^space
  have hlim : Guard.limit bank q i j k r h ≤ lease :=
    DriveWidth.space_bound ha hu' depth hbank hL hR hO hi hj hk hr
  obtain ⟨lo,stride,upper,hp',hw',harea⟩ := geometry hq hi hj hO hp hw₂ hlim hlease
  refine ⟨t₃,_,result off bank q r h,j^h*q,E,E.run_compile (by omega),
    timing hu ha depth hα toll q,hptr,hstep,lo,stride,upper,hlease,hp',hw',hq',?_,?_,?_⟩
  · intro z hz hi' hj' hz'
    exact (save₃ z hz hi' hj' hz').trans
      ((save₂ z (by omega) hz').trans (save₁ z hz hi' hj' hz'))
  · intro addr haddr
    change addr.val < off.val ∨ off.val+lease ≤ addr.val at haddr
    rw [hm,frame₂ _ (by omega),frame₁ _ (by omega)]
  · intro lane M B hM hB x y
    obtain ⟨v,hv,read⟩ := decode enc t₁ off lane (physical bank q r h)
    have hc := populated lit read
    have hM' := read_matrix read (preserve_inputs hM hx (by omega) frame₁)
    have hB' := read_matrix read (preserve_inputs hB hy (by omega) frame₁)
    have hxy : x.val*j^h+y.val < r^h :=
      (Address.digit_lt (x.isLt.trans_le hp) (y.isLt.trans_le hw₂)).trans_le
        (by rw [← mul_pow]; exact Nat.pow_le_pow_left hO h)
    let wire : Fin (physical bank q r h) :=
      ⟨Arena.wires bank q r h+(x.val*j^h+y.val),Nat.add_lt_add_left hxy _⟩
    have hz := (cell_virtual wire _).mpr (mul lane v M B hv hc hM' hB' x y wire rfl)
    change Enc (Image.codec enc) t₂ (word b
      (off.val+(Arena.wires bank q r h+(x.val*j^h+y.val))*q)) lane ((M*B) x y) at hz
    rw [show off.val+(Arena.wires bank q r h+(x.val*j^h+y.val))*q =
      result off bank q r h+x.val*(j^h*q)+y.val*q by unfold result; ring] at hz
    intro z
    rw [hit,hm]; exact hz z

theorem accelerated (enc : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0 < η) :
    Family enc g (fun u p l w => p≤u ∧ l≤Nat.sqrt (u-1)+1 ∧ w≤u) (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1/(4*(C:ℝ)) < η/4 ∧
      Family enc g (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) (1+(C:ℝ)+η/2) := by
  obtain ⟨hn,C,hC,hηC,hw⟩ := Relocate.accelerated enc (g+1) hη
  have hcn : 0 ≤ (C:ℝ) := by positivity
  exact ⟨family (by linarith) hn,C,hC,hηC,family (by linarith) hw⟩

end WMI.Packed.Call.Displaced

