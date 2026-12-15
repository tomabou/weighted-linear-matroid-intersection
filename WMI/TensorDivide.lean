import WMI.PackedWalk
import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Tactic.Ring

/-! Binary long division step for the wide branch's packed positions.
This does not add a division instruction to the ISA. -/
namespace WMI.TensorPrune.Divide

open WMI.RAM WMI.Packed.Walk
variable {b : ℕ}

def start : List Op :=
  [.lit 249 1,.alu .sub 241 241 249,.alu .shr 246 240 241,.alu .band 246 246 249,
   .alu .shl 243 243 249,.alu .shl 244 244 249,.alu .add 244 244 246,.alu .lt 247 244 242]
def subtract : List Op := [.alu .sub 244 244 242,.alu .add 243 243 249]
def step : Cmd := .seq (block start) (.branch 247 .skip (block subtract))
def program : Cmd := .loop 241 step

structure Args (s : State b) (n i L q r : ℕ) : Prop where
  val : s.reg 240 = word b n
  remBits : s.reg 241 = word b i
  divisor : s.reg 242 = word b L
  quot : s.reg 243 = word b q
  rest : s.reg 244 = word b r

private theorem shl1 (x : ℕ) (hb : 1<b) :
    Bin.eval .shl (word b x) (word b 1) = word b (2*x) := by
  have hf : 1<2^b := Nat.one_lt_two_pow (by omega)
  rw [Bin.eval,word_exact hf,ite_eq_left hb]
  change word b (2*(word b x).val)=_
  apply Fin.ext
  simp only [word_val]
  rw [Nat.mul_mod 2 (x % 2^b),Nat.mod_mod,←Nat.mul_mod]

private theorem low (n i : ℕ) (hn : n<2^b) (hi : i<b) (hb : 1<b) :
    Bin.eval .band (Bin.eval .shr (word b n) (word b i)) (word b 1) =
      word b ((n >>> i)%2) := by
  have hf : 1<2^b := Nat.one_lt_two_pow (by omega)
  have hi' : i<2^b := hi.trans Nat.lt_two_pow_self
  have ht : n>>>i < 2^b := (Nat.shiftRight_le _ _).trans_lt hn
  have he : Bin.eval .shr (word b n) (word b i) = word b (n>>>i) := by
    rw [Bin.eval,word_exact hi',ite_eq_left hi,word_exact hn]
  change word b ((Bin.eval .shr (word b n) (word b i)).val &&& (word b 1).val) = _
  rw [he,word_exact ht,word_exact hf]
  congr 1
  exact Nat.and_one_is_mod _

private theorem prefix_eq (n i : ℕ) :
    n >>> i = 2*(n >>> (i+1)) + (n>>>i)%2 := by
  have hm := Nat.mod_add_div (n >>> i) 2
  have he : (n>>>i)/2 = n>>>(i+1) := by
    rw [Nat.shiftRight_add]
    simp [Nat.shiftRight_eq_div_pow]
  omega

theorem one_bit {s : State b} {n i L q r : ℕ}
    (h : Args s n (i+1) L q r) (hn : n<2^b) (hi : i+1≤b) (hb : 1<b)
    (hL : 0<L) (hLf : L<2^b) (hr : r<L) (hpre : n >>> (i+1) = q*L+r) :
    ∃ k t q' r', Exec step s k t ∧ k≤11 ∧ Args t n i L q' r' ∧
      r'<L ∧ n>>>i=q'*L+r' ∧ t.mem=s.mem := by
  have hc : i+1<2^b := hi.trans_lt Nat.lt_two_pow_self
  have hv := Nat.shiftRight_le n i
  have hf := prefix_eq n i
  rw [hpre] at hf
  let u := execute start s
  let a := 2*q
  let z := 2*r+(n>>>i)%2
  have hz : z<2*L := by dsimp [z]; omega
  have hprefix : n>>>i = a*L+z := calc
    _ = 2*(q*L+r)+(n>>>i)%2 := hf
    _ = _ := by dsimp [a,z]; ring
  have hZfit : z < 2^b := by omega
  have hAfit : a < 2^b := by
    have ha := Nat.le_mul_of_pos_right a hL
    omega
  have next : u.reg 241 = word b i := by
    change Bin.eval .sub (s.reg 241) (word b 1) = _
    rw [h.remBits,wSub hc (by omega)]
    rfl
  have qa : u.reg 243 = word b a := by
    change Bin.eval .shl (s.reg 243) (word b 1) = _
    rw [h.quot,shl1 _ hb]
  have rz : u.reg 244 = word b z := by
    change Bin.eval .add (Bin.eval .shl (s.reg 244) (word b 1))
      (Bin.eval .band (Bin.eval .shr (s.reg 240) (u.reg 241)) (word b 1)) = _
    rw [h.rest,h.val,next,shl1 _ hb,low _ _ hn (by omega) hb,wAdd]
  have guard : u.reg 247 = word b (if z<L then 1 else 0) := by
    change Bin.eval .lt (u.reg 244) (s.reg 242) = _
    rw [rz,h.divisor,Bin.eval,word_exact hZfit,word_exact hLf]
  by_cases hstop : z<L
  · rw [ite_eq_left hstop] at guard
    exact ⟨10,u,a,z,.seq (block_exec _ _) (.yes
      (guard ▸ wNonzero (Nat.one_lt_two_pow (by omega)) (by decide)) .skip),by omega,
      ⟨h.val,next,h.divisor,qa,rz⟩,hstop,hprefix,rfl⟩
  · rw [ite_eq_right hstop] at guard
    let t := execute subtract u
    refine ⟨11,t,a+1,z-L,.seq (block_exec _ _) (.no guard (block_exec _ _)),by omega,
      ⟨h.val,next,h.divisor,?_,?_⟩,by omega,?_,rfl⟩
    · change Bin.eval .add (u.reg 243) (word b 1) = _
      rw [qa,wAdd]
    · change Bin.eval .sub (u.reg 244) (s.reg 242) = _
      rw [rz,h.divisor,wSub hZfit (by omega)]
    · rw [hprefix,Nat.add_mul,Nat.one_mul]
      omega


theorem iterate {s : State b} {n i L q r : ℕ}
    (h : Args s n i L q r) (hn : n<2^b) (hi : i≤b) (hb : 1<b)
    (hL : 0<L) (hLf : L<2^b) (hr : r<L) (hpre : n>>>i=q*L+r) :
    ∃ k t, Exec program s k t ∧ k≤13*i+1 ∧
      Args t n 0 L (n/L) (n%L) ∧ t.mem=s.mem := by
  induction i generalizing s q r with
  | zero =>
    simp only [Nat.shiftRight_zero] at hpre
    have hh : n = r+L*q := by rw [Nat.mul_comm L q]; omega
    have hq₀ : n/L=q := by rw [hh,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hr,Nat.zero_add]
    have hr₀ : n%L=r := by rw [hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    exact ⟨1,s,.stop h.remBits,by omega,by rwa [hq₀,hr₀],rfl⟩
  | succ i ih =>
    obtain ⟨k,u,q',r',hu,hk,hU,hr',hp,hm⟩ := one_bit h hn hi hb hL hLf hr hpre
    obtain ⟨l,t,ht,hl,hT,hf⟩ := ih hU (by omega) hr' hp
    have hFit : i+1<2^b := hi.trans_lt Nat.lt_two_pow_self
    exact ⟨_,t,.more (h.remBits ▸ wNonzero hFit (by omega)) hu ht,by omega,hT,hf.trans hm⟩

def widthInit : List Op :=
  [.lit 249 1,.lit 241 0,.alu .sub 248 241 249,.lit 243 0,.lit 244 0]
def widthStep : List Op := [.alu .shr 248 248 249,.alu .add 241 241 249]
def width : Cmd := .loop 248 (block widthStep)
def whole : Cmd := .seq (block widthInit) (.seq width program)

private theorem width_loop {s : State b} {r c : ℕ} (hb : 1<b) (hf : r+c<2^b)
    (hm : s.reg 248=word b (2^r-1))
    (hc : s.reg 241=word b c)
    (ho : s.reg 249=word b 1) (hR : r≤b) :
    ∃ t, Exec width s (4*r+1) t ∧ t.reg 241=word b (c+r) ∧ t.mem=s.mem ∧
      (∀ z : Reg, z≠241 → z≠248 → t.reg z=s.reg z) := by
  induction r generalizing s c with
  | zero =>
    refine ⟨s,.stop (by simpa using hm),by simpa using hc,rfl,fun _ _ _ => rfl⟩
  | succ r ih =>
    let u := execute widthStep s
    have hp : 2^(r+1)-1<2^b := by
      have := Nat.pow_le_pow_right (by decide : 2>0) hR
      have := Nat.two_pow_pos (r+1)
      omega
    have hn : s.reg 248 ≠ word b 0 := by
      rw [hm]
      have : 1<2^(r+1) := Nat.one_lt_two_pow (by omega)
      exact wNonzero hp (by omega)
    have hu : u.reg 248=word b (2^r-1) := by
      change Bin.eval .shr (s.reg 248) (s.reg 249) = _
      rw [hm,ho,Bin.eval,word_exact (Nat.one_lt_two_pow (by omega)),ite_eq_left hb,word_exact hp,
        Nat.shiftRight_eq_div_pow,Nat.pow_one]
      congr 1
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos r
      omega
    have hcu : u.reg 241=word b (c+1) := by
      change Bin.eval .add (s.reg 241) (s.reg 249) = _
      rw [hc,ho,wAdd]
    obtain ⟨t,ht,hval,hmem,hreg⟩ := ih (by omega) hu hcu ho (by omega)
    have he : Exec width s (4*(r+1)+1) t := by
      rw [show 4*(r+1)+1=1+widthStep.length+1+(4*r+1) by simp [widthStep];omega]
      exact .more hn (block_exec _ _) ht
    refine ⟨t,he,?_,hmem,?_⟩
    · rw [hval]; congr 1; omega
    · intro z h0 h1
      rw [hreg _ h0 h1]
      simp [u,widthStep,Op.exec,State.put,h0,h1]

theorem exec_whole {s : State b} {n L : ℕ}
    (hN : s.reg 240=word b n) (hD : s.reg 242=word b L)
    (hb : 1<b) (hn : n<2^b) (hL : 0<L) (hLf : L<2^b)
    :
    ∃ t k, Exec whole s k t ∧
      k ≤ 17*b+7 ∧ Args t n 0 L (n/L) (n%L) ∧ t.mem=s.mem := by
  let u := execute widthInit s
  have hMu : u.reg 248=word b (2^b-1) := by
    change Bin.eval .sub (word b 0) (word b 1) = _
    rw [Bin.eval,word_exact (by have := Nat.two_pow_pos b; omega),
      word_exact (Nat.one_lt_two_pow (by omega)),Nat.zero_add]
  obtain ⟨v,hv,hc,hmem,keep⟩ := width_loop (s:=u) (r:=b) (c:=0) hb
    (by simpa using Nat.lt_two_pow_self (n:=b)) hMu rfl rfl (Nat.le_refl _)
  have hV : Args v n b L 0 0 :=
    ⟨(keep _ (by decide) (by decide)).trans hN,by simpa using hc,
      (keep _ (by decide) (by decide)).trans hD,keep _ (by decide) (by decide),
      keep _ (by decide) (by decide)⟩
  have hz : n>>>b=0*L+0 := by rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hn]; simp
  obtain ⟨k,t,he,hk,hT,hm⟩ := iterate hV hn (Nat.le_refl _) hb hL hLf hL hz
  have exec : Exec whole s (5+(4*b+1+k)) t :=
    .seq (block_exec _ _) (.seq hv he)
  exact ⟨t,_,exec,by omega,hT,hm.trans hmem⟩

theorem compiled {s : State b} {n L : ℕ}
    (hN : s.reg 240=word b n) (hD : s.reg 242=word b L)
    (hb : 1<b) (hn : n<2^b) (hL : 0<L) (hLf : L<2^b)
    (fit : whole.span<2^b) :
    ∃ t k, RAM.run (compile whole) k (word b 0) s = some t ∧
      k ≤ 17*b+8 ∧ Args t n 0 L (n/L) (n%L) ∧ t.mem=s.mem := by
  obtain ⟨t,k,he,hk,hT,hm⟩ := exec_whole hN hD hb hn hL hLf
  exact ⟨t,_,he.run_compile fit,by omega,hT,hm⟩

theorem saves (z : Reg) (h : z.val < 240 ∨ 249 < z.val) :
    WMI.Packed.Rows.saves z whole = true := by
  have hn (w : Reg) (hw : 240 ≤ w.val ∧ w.val ≤ 249) : z ≠ w := by
    intro e
    rw [e] at h
    omega
  simp [whole,widthInit,width,widthStep,program,step,start,subtract,block,
    WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,hn 241 (by decide),hn 243 (by decide),hn 244 (by decide),
    hn 246 (by decide),hn 247 (by decide),hn 248 (by decide),hn 249 (by decide)]

end WMI.TensorPrune.Divide
