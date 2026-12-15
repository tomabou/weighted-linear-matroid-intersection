import WMI.PackedDigits
import WMI.PackedNodes

/-!
# Uniform digit-interleaving without a permutation table

Given runtime row and column coordinates and the height, compute the
wire number `Digits.addr` for a rectangular tensor power. There is no
division instruction: the most significant digit in a fixed radix is
bounded by that radix, so repeated subtraction at each level suffices.
All counters, both powers and the digit accumulator are machine words.
-/

namespace WMI.Packed.Morton
open WMI.RAM WMI.Packed.Walk WMI.Packed.Tensor.Recipe WMI.Packed.Digits
variable {b x p q u k a c h acc : ℕ} {s : State b}

def test : List Op := [.alu .lt 105 100 101,.alu .eq 105 105 104]

def step : List Op := [.alu .sub 100 100 101,.alu .add 103 103 102]

def extractLoop : Cmd := .loop 105 (block (step ++ test))

def extract : Cmd := .seq (block test) extractLoop

structure Divide (s : State b) (x p k acc : ℕ) : Prop where
  num : s.reg 100 = word b x
  denom : s.reg 101 = word b p
  rad : s.reg 102 = word b k
  value : s.reg 103 = word b acc
  zero : s.reg 104 = word b 0

private theorem tested (h : Divide s x p k acc)
    (hx : x < 2^b) (hp : p < 2^b) (hb : 1 < 2^b) :
    (execute test s).reg 105 = word b (if x < p then 0 else 1) := by
  change Bin.eval .eq (Bin.eval .lt (s.reg 100) (s.reg 101)) (s.reg 104) = _
  rw [h.num,h.denom,h.zero,Bin.eval,Bin.eval,word_exact hx,word_exact hp]
  split
  · rw [word_exact hb,word_exact (show 0 < 2^b by omega)]; rfl
  · simp

private theorem divide_loop (state : Divide s (q*p+u) p k acc)
    (ht : s.reg 105 = word b (if q*p+u < p then 0 else 1))
    (hu : u < p) (hf : q*p+u < 2^b) (hp : p < 2^b) (hb : 1 < 2^b) :
    ∃ t, Exec extractLoop s (1+6*q) t ∧ t.reg 100 = word b u ∧
      t.reg 103 = word b (acc+q*k) ∧ t.mem = s.mem := by
  induction q generalizing s acc with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,ite_eq_left hu] at ht
    exact ⟨s,.stop ht,by simpa using state.num,by simpa using state.value,rfl⟩
  | succ q ih =>
    let v := execute step s
    have hx : p ≤ (q+1)*p+u := by rw [Nat.succ_mul]; omega
    have H : Divide v (q*p+u) p k (acc+k) := by
      refine ⟨?_,state.denom,state.rad,?_,state.zero⟩
      · change Bin.eval .sub (s.reg 100) (s.reg 101) = _
        rw [state.num,state.denom,wSub hf hx,show (q+1)*p+u-p=q*p+u by rw [Nat.succ_mul]; omega]
      · change Bin.eval .add (s.reg 103) (s.reg 102) = _
        rw [state.value,state.rad,wAdd]
    have hf' : q*p+u < 2^b := by rw [Nat.succ_mul] at hf; omega
    let w := execute test v
    have H' : Divide w (q*p+u) p k (acc+k) := ⟨H.num,H.denom,H.rad,H.value,H.zero⟩
    obtain ⟨t,he,hn,ha,hm⟩ := ih H' (tested H hf' hp hb) hf'
    rw [ite_eq_right (Nat.not_lt.mpr hx)] at ht
    have ex : Exec extractLoop s (1+6*(q+1)) t := by
      rw [show 1+6*(q+1)=1+(step++test).length+1+(1+6*q) by simp [step,test]; omega]
      exact .more (ht ▸ wNonzero hb (by decide)) (block_exec _ _) he
    exact ⟨t,ex,hn,by rw [ha,Nat.succ_mul q k]; congr 1; omega,hm⟩

theorem extract_exec (state : Divide s (q*p+u) p k acc)
    (hu : u < p) (hf : q*p+u < 2^b) (hp : p < 2^b) (hb : 1 < 2^b) :
    ∃ t, Exec extract s (3+6*q) t ∧ t.reg 100 = word b u ∧
      t.reg 103 = word b (acc+q*k) ∧ t.mem = s.mem := by
  have ht : Divide (execute test s) (q*p+u) p k acc :=
    ⟨state.num,state.denom,state.rad,state.value,state.zero⟩
  obtain ⟨t,he,hn,ha,hm⟩ := divide_loop ht (tested state hf hp hb) hu hf hp hb
  rw [show 3+6*q = test.length+(1+6*q) by simp [test]; omega]
  exact ⟨t,.seq (block_exec _ _) he,hn,ha,hm⟩

/-- Extract the leading digit of coordinate `idx`, and add the digit
times the scale register to the interleaved index. -/
def pop (a : ℕ) (idx scale : Reg) : Cmd :=
  .seq (powInto a 108 101)
    (.seq (block [.mov 100 idx,.mov 102 scale]) (.seq extract (.op (.mov idx 100))))

private theorem pop_exec (idx scale : Reg) (hi : 106 ≤ idx.val) (hs : 106 ≤ scale.val)
    (hx : s.reg idx = word b (q*a^h+u)) (hk : s.reg scale = word b k)
    (hv : s.reg 103 = word b acc) (hz : s.reg 104 = word b 0) (hh : s.reg 108 = word b h)
    (hu : u < a^h) (hf : q*a^h+u < 2^b) (hp : a^h < 2^b) (hb : 1 < 2^b) (hd : h < 2^b) :
    ∃ t, Exec (pop a idx scale) s (12+4*h+6*q) t ∧
      t.reg idx = word b u ∧ t.reg 103 = word b (acc+q*k) ∧ t.mem = s.mem := by
  obtain ⟨p,he,hp',hm⟩ := powInto_exec a h 108 101 (by decide) hh hd
  have hsav (z : Reg) (hz : 103 ≤ z.val) : p.reg z = s.reg z := by
    apply Rows.saved he
    apply powInto_saves
    all_goals simp [Fin.ext_iff]; omega
  let v := execute [.mov 100 idx,.mov 102 scale] p
  have H : Divide v (q*a^h+u) (a^h) k acc := by
    refine ⟨(hsav idx (by omega)).trans hx,hp',?_,(hsav 103 (by decide)).trans hv,
      (hsav 104 (by decide)).trans hz⟩
    change (p.put 100 (p.reg idx)).reg scale = _
    rw [State.put_ne _ _ (by simp [Fin.ext_iff]; omega : scale ≠ 100),hsav scale (by omega),hk]
  obtain ⟨t,het,hxt,hat,hmt⟩ := extract_exec H hu hf hp hb
  rw [show 12+4*h+6*q = 6+4*h+(2+(3+6*q+1)) by omega]
  refine ⟨t.put idx (t.reg 100),.seq he (.seq (block_exec _ _) (.seq het .op)),?_,?_,hmt.trans hm⟩
  · rw [State.put_eq,hxt]
  · rw [State.put_ne _ _ (by simp [Fin.ext_iff]; omega : (103 : Reg) ≠ idx),hat]

def tick : List Op := [.alu .sub 108 108 109,.alu .mul 103 103 111]

def body (a c : ℕ) : Cmd :=
  .seq (block tick) (.seq (pop a 106 110) (pop c 107 109))

def loop (a c : ℕ) : Cmd := .loop 108 (body a c)

structure Active (s : State b) (a c h x y acc : ℕ) : Prop where
  row : s.reg 106 = word b x
  col : s.reg 107 = word b y
  depth : s.reg 108 = word b h
  one : s.reg 109 = word b 1
  scale : s.reg 110 = word b c
  base : s.reg 111 = word b (a*c)
  zero : s.reg 104 = word b 0
  value : s.reg 103 = word b acc

private theorem body_exec (x : Fin a) (y : Fin c) (u : Fin (a^h)) (v : Fin (c^h))
    (state : Active s a c (h+1) (tile a h (x,u)).val (tile c h (y,v)).val acc)
    (ha : a^(h+1) < 2^b) (hc : c^(h+1) < 2^b) (hd : h+1 < 2^b) :
    ∃ t, Exec (body a c) s (26+8*h+6*(x.val+y.val)) t ∧
      Active t a c h u.val v.val (acc*(a*c)+x.val*c+y.val) ∧ t.mem = s.mem := by
  let z := execute tick s
  have hb : 1 < 2^b := by omega
  have hz : z.reg 108 = word b h := by
    change Bin.eval .sub (s.reg 108) (s.reg 109) = _
    rw [state.depth,state.one,wSub hd (by omega)]
    rfl
  have hv : z.reg 103 = word b (acc*(a*c)) := by
    change Bin.eval .mul (s.reg 103) (s.reg 111) = _
    rw [state.value,state.base,wMul]
  have h₁ : z.reg 106 = word b (x.val*a^h+u.val) := by rw [← tile_val]; exact state.row
  have h₂ : x.val*a^h+u.val < 2^b := by rw [← tile_val]; exact (tile a h (x,u)).isLt.trans ha
  have h₃ : a^h < 2^b := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt x.isLt) (Nat.le_succ h)).trans_lt ha
  obtain ⟨p,ep,xp,hp,mp⟩ := pop_exec 106 110 (by decide) (by decide)
    h₁ (show z.reg 110 = word b c from state.scale) hv state.zero hz u.isLt h₂ h₃ hb (by omega)
  have g₁ : p.reg 107 = word b (y.val*c^h+v.val) := by
    rw [Rows.saved ep 107 rfl,← tile_val]; exact state.col
  have g₂ : y.val*c^h+v.val < 2^b := by rw [← tile_val]; exact (tile c h (y,v)).isLt.trans hc
  have g₃ : c^h < 2^b := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt y.isLt) (Nat.le_succ h)).trans_lt hc
  have p1 : p.reg 109 = word b 1 := (Rows.saved ep 109 rfl).trans state.one
  have p0 : p.reg 104 = word b 0 := (Rows.saved ep 104 rfl).trans state.zero
  have ph : p.reg 108 = word b h := (Rows.saved ep 108 rfl).trans hz
  obtain ⟨t,et,yt,ht,mt⟩ := pop_exec 107 109 (by decide) (by decide)
    g₁ p1 hp p0 ph v.isLt g₂ g₃ hb (by omega)
  have he : Exec (body a c) s (26+8*h+6*(x.val+y.val)) t := by
    rw [show 26+8*h+6*(x.val+y.val)=tick.length+((12+4*h+6*x.val)+(12+4*h+6*y.val)) by
      simp [tick]; omega]
    exact .seq (block_exec _ _) (.seq ep et)
  rw [Nat.mul_one] at ht
  exact ⟨t,he,⟨(Rows.saved et 106 rfl).trans xp,yt,(Rows.saved et 108 rfl).trans ph,
    (Rows.saved he 109 rfl).trans state.one,(Rows.saved he 110 rfl).trans state.scale,
    (Rows.saved he 111 rfl).trans state.base,(Rows.saved he 104 rfl).trans state.zero,ht⟩,
    mt.trans mp⟩

private theorem loop_exec (x : Fin (a^h)) (y : Fin (c^h))
    (state : Active s a c h x.val y.val acc)
    (ha : a^h < 2^b) (hc : c^h < 2^b) (hd : h < 2^b) :
    ∃ t n, Exec (loop a c) s n t ∧ n ≤ 1+(28+6*(a+c))*h+4*h*h ∧
      t.reg 103 = word b (acc*(a*c)^h+(addr a c h (x,y)).val) ∧ t.mem = s.mem := by
  induction h generalizing s acc with
  | zero =>
    have hr : (addr a c 0 (x,y)).val = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (addr a c 0 (x,y)).isLt)
    exact ⟨s,1,.stop state.depth,by simp,by simpa [hr] using state.value,rfl⟩
  | succ h ih =>
    obtain ⟨⟨x,u⟩,rfl⟩ := (tile a h).surjective x
    obtain ⟨⟨y,v⟩,rfl⟩ := (tile c h).surjective y
    obtain ⟨p,ep,hp,mp⟩ := body_exec x y u v state ha hc hd
    have h₁ := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt x.isLt) (Nat.le_succ h)).trans_lt ha
    have h₂ := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt y.isLt) (Nat.le_succ h)).trans_lt hc
    obtain ⟨t,n,et,hn,ht,mt⟩ := ih u v hp h₁ h₂ (by omega)
    refine ⟨t,_,.more (state.depth ▸ wNonzero hd (by omega)) ep et,?_,?_,mt.trans mp⟩
    · rw [Nat.mul_succ (28+6*(a+c)) h,Nat.mul_succ (4*(h+1)) h,Nat.mul_succ 4 h,
        Nat.add_mul (4*h) 4 h]
      omega
    · rw [ht,addr_tile a c h (x,y) (u,v),tile_val,Nat.pow_succ]
      change word b _ = word b (acc*((a*c)^h*(a*c))+((y.val+c*x.val)*(a*c)^h+
        (addr a c h (u,v)).val))
      congr 1
      ring

def init (a c : ℕ) : List Op :=
  [.lit 109 1,.lit 110 c,.lit 111 (a*c),.lit 104 0,.lit 103 0]

def code (a c : ℕ) : Cmd := .seq (block (init a c)) (loop a c)
def charge (a c h : ℕ) := 6+(28+6*(a+c))*h+4*h*h

theorem exec (x : Fin (a^h)) (y : Fin (c^h))
    (hx : s.reg 106 = word b x.val) (hy : s.reg 107 = word b y.val)
    (hh : s.reg 108 = word b h)
    (ha : a^h < 2^b) (hc : c^h < 2^b) (hd : h < 2^b) :
    ∃ t n, Exec (code a c) s n t ∧ n ≤ charge a c h ∧
      t.reg 103 = word b (addr a c h (x,y)).val ∧ t.mem = s.mem := by
  have hv : Active (execute (init a c) s) a c h x.val y.val 0 :=
    ⟨hx,hy,hh,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,n,he,hn,ht,hm⟩ := loop_exec x y hv ha hc hd
  exact ⟨t,_,.seq (block_exec _ _) he,by simp only [init,List.length_cons,List.length_nil,charge]; omega,
    by simpa using ht,hm⟩

theorem saves (a c : ℕ) (z : Reg)
    (hz : z.val < 66 ∨ 69 < z.val ∧ z.val < 100 ∨ 111 < z.val) :
    Rows.saves z (code a c) = true := by
  have hp (v : ℕ) : Rows.saves z (powInto v 108 101) = true := by
    apply powInto_saves
    all_goals simp [Fin.ext_iff]; omega
  simp only [code,init,loop,body,pop,extract,extractLoop,step,test,tick,
    List.cons_append,List.nil_append,block,Rows.saves,Rows.silent,hp,
    Bool.and_eq_true,bne_iff_ne,ne_eq,Fin.ext_iff]
  norm_num
  repeat' apply And.intro
  all_goals omega

end WMI.Packed.Morton
