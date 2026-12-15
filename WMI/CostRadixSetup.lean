import WMI.CostRadixEncode

/-!
# Cold dimensions and radix layout on the physical Word-RAM

Computes ceil(log₂(n+1)) as 1+floor(log₂ n) by shifts. The radix is
larger than n and at most 2n. Scratch starts above the entire original
prepared objective tape, so this sorter can run inside the wide
producer without damaging the still-needed objective data.
-/
namespace WMI.Cost.Radix
open WMI.RAM WMI.Contract WMI.Cold

variable {F : Type} {r n d b : ℕ} {a : Problem F r n} {s t : State b}

def baseBits (n : ℕ) := n.log2+1
def base (n : ℕ) := 2^(baseBits n)
def passes (d : ℕ) := 2*d+2

def layout (r n : ℕ) : Layout :=
  let p := scratch r n+n+r
  ⟨p,p+n,p+n+n,p+n+n+base n⟩

theorem base_gt (n : ℕ) : n < base n := Nat.lt_log2_self

theorem base_le {n : ℕ} (hn : 0<n) : base n ≤ 2*n := by
  unfold base baseBits
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))

theorem enoughDigits (n d : ℕ) : 2*(n+2)^d < (base n)^(passes d) := by
  have hg := base_gt n
  have hb : 2 ≤ base n := by unfold base baseBits;rw [pow_succ'];have := Nat.two_pow_pos n.log2;omega
  have hsq : n+2 ≤ (base n)^2 := by nlinarith
  have hw := Nat.pow_le_pow_left hsq d
  have hr : 2 < (base n)^2 := by nlinarith
  unfold passes
  rw [pow_add, pow_mul, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_le_of_lt hw hr (Nat.pow_pos (by omega))

theorem even_layout (r n d : ℕ) : (layout r n).after (passes d) = layout r n := by
  have eq (P : Layout) (d : ℕ) : P.after (2*d) = P := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show 2*(d+1)=2*d+1+1 by omega,Layout.after,Layout.after]
      exact ih
  exact eq _ (d+1)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]
private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.mul_mod]
private theorem half {x : ℕ} (hx : x<2^b) (hb : 1<b) :
    Bin.eval .shr (word b x) (word b 1) = word b (x/2) := by
  rw [Bin.eval,word_exact hx,word_exact (hb.trans Nat.lt_two_pow_self),
    ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one]

def logInit : List Op := [.alu .shr 188 204 201,.lit 190 0]
def keysLayout : List Op :=
  [.alu .add 190 190 201,.alu .shl 130 201 190,.mov 131 204,
   .alu .add 132 207 204,.alu .add 132 132 203,.alu .add 133 132 204,.alu .add 134 133 204,
   .alu .add 135 134 130,.lit 136 0,.alu .sub 137 130 201]
def prepareCmd (d : ℕ) :=
  Cmd.seq (block Cold.boot) (.seq (block (Prepare.power d)) (.seq (block logInit)
    (.seq (.loop 188 (block Counter.shift)) (block keysLayout))))

structure Header (s : State b) (r n : ℕ) : Prop where
  one : s.reg 201 = word b 1
  rows : s.reg 203 = word b r
  cols : s.reg 204 = word b n
  left : s.reg 205 = word b (n+2)
  start : s.reg 207 = word b (scratch r n)

theorem headed (hr : s.mem (word b 0) = word b r) (hn : s.mem (word b 1) = word b n) :
    Header (execute Cold.boot s) r n := by
  refine ⟨rfl,hr,hn,?_,?_⟩
  · change Bin.eval .add (word b 2) (s.mem (word b 1)) = _
    rw [hn,add,Nat.add_comm]
  · change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))) (Bin.eval .mul (s.mem (word b 0))
      (s.mem (word b 1))) = _
    rw [hr,hn,add,mul,add,add]
    rfl

theorem pow_header (h : Header s r n) (d : ℕ) :
    Header (execute (Prepare.power d) s) r n ∧
      (execute (Prepare.power d) s).reg 5 = word b ((n+2)^d) ∧
      (execute (Prepare.power d) s).mem = s.mem := by
  induction d with
  | zero => exact ⟨⟨h.one,h.rows,h.cols,h.left,h.start⟩,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨g,p,hm⟩ := ih
    rw [Prepare.power,execute_append]
    refine ⟨⟨g.one,g.rows,g.cols,g.left,g.start⟩,?_,hm⟩
    change Bin.eval .mul ((execute (Prepare.power d) s).reg 5) ((execute (Prepare.power d) s).reg 205) = _
    rw [p,g.left,mul,pow_succ]

def avoid (j : Reg) : Op → Bool
  | .store .. => true
  | .lit d _ | .mov d _ | .alu _ d _ _ | .load d _ => d != j
def stable (j : Reg) : Cmd → Bool
  | .skip => true
  | .op o => avoid j o
  | .seq p q | .branch _ p q => stable j p && stable j q
  | .loop _ p => stable j p

theorem preserved {p : Cmd} {k : ℕ} {j : Reg} (he : Exec p s k t) (hp : stable j p = true) :
    t.reg j = s.reg j := by
  induction he with
  | skip | stop => rfl
  | @op s op =>
    cases op <;> simp only [stable,avoid,bne_iff_ne] at hp
    all_goals first | rfl | exact State.put_ne _ _ (Ne.symm hp)
  | seq _ _ a b =>
    rw [stable,Bool.and_eq_true] at hp
    exact (b hp.2).trans (a hp.1)
  | yes _ _ a =>
    rw [stable,Bool.and_eq_true] at hp
    exact a hp.1
  | no _ _ a =>
    rw [stable,Bool.and_eq_true] at hp
    exact a hp.2
  | more _ _ _ a b =>
    exact (b hp).trans (a hp)

theorem current_layout (h : Header s r n) (hcount : s.reg 190 = word b n.log2)
    (hfit : baseBits n < b) :
    let u := execute keysLayout s
    ABI (execute boot u) (layout r n) n (base n) 0 (base n-1) ∧
      u.reg 190 = word b (baseBits n) := by
  intro u
  have hn : (baseBits n) < 2^b := hfit.trans Nat.lt_two_pow_self
  have hc : u.reg 190 = word b (baseBits n) := by
    change Bin.eval .add (s.reg 190) (s.reg 201) = _
    rw [hcount,h.one,add];rfl
  have hb : u.reg 130 = word b (base n) := by
    change Bin.eval .shl (s.reg 201) (u.reg 190) = _
    have h1 : 1 < 2^b := by
      have h : 1 ≤ baseBits n := by unfold baseBits;omega
      exact (h.trans_lt hfit).trans Nat.lt_two_pow_self
    rw [h.one,hc,Bin.eval,word_exact hn,word_exact h1,ite_eq_left hfit,Nat.shiftLeft_eq,Nat.one_mul]
    rfl
  have hs : u.reg 132 = word b (layout r n).src := by
    change Bin.eval .add (Bin.eval .add (s.reg 207) (s.reg 204)) (s.reg 203) = _
    rw [h.start,h.cols,h.rows,add,add];rfl
  have hd : u.reg 133 = word b (layout r n).dst := by
    change Bin.eval .add (u.reg 132) (s.reg 204) = _
    rw [hs,h.cols,add];rfl
  have hh : u.reg 134 = word b (layout r n).count := by
    change Bin.eval .add (u.reg 133) (s.reg 204) = _
    rw [hd,h.cols,add];rfl
  have hk : u.reg 135 = word b (layout r n).keys := by
    change Bin.eval .add (u.reg 134) (u.reg 130) = _
    rw [hh,hb,add];rfl
  refine ⟨⟨hb,h.cols,hs,hd,hh,hk,rfl,?_,rfl,rfl⟩,hc⟩
  change Bin.eval .sub (u.reg 130) (s.reg 201) = _
  rw [hb,h.one]
  have hr : base n < 2^b := Nat.pow_lt_pow_right (by decide : 1<2) hfit
  have hval : (word b (base n)).val = (base n-1)+1 := by
    rw [word_exact hr]
    have := base_gt n
    omega
  apply Fin.ext
  rw [WMI.Cost.Digit.dec hval,word_exact (by
    have h := Nat.pow_lt_pow_right (by decide : 1<2) hfit
    unfold base at *;omega)]

theorem prep {W : ℕ} (hr : s.mem (word b 0) = word b r) (hn : s.mem (word b 1) = word b n)
    (hd : W=(n+2)^d) (hnf : n < 2^b) (hfit : baseBits n < b) :
    ∃ t, Exec (prepareCmd d) s (d+23+4*n.log2) t ∧
      ABI (execute boot t) (layout r n) n (base n) 0 (base n-1) ∧
      t.reg 190 = word b (baseBits n) ∧ t.reg 201 = word b 1 ∧
      t.reg 5 = word b W ∧ t.mem = s.mem := by
  let u := execute Cold.boot s
  let v := execute (Prepare.power d) u
  let w := execute logInit v
  have huv : Header u r n := headed hr hn
  obtain ⟨hV,hW,hmem⟩ := pow_header huv d
  have hb : 1<b := by unfold baseBits at hfit;omega
  have hpre : Counter.Scanning w n 0 := by
    refine ⟨rfl,hV.one,?_⟩
    change Bin.eval .shr (v.reg 204) (v.reg 201) = _
    rw [hV.cols,hV.one,half hnf hb]
  obtain ⟨x,hx,hC,hm⟩ := Counter.scan hpre hb hnf
  have same (j : Reg) (h : stable j (.loop 188 (block Counter.shift)) = true)
      (h' : w.reg j = v.reg j) : x.reg j = v.reg j :=
    (preserved hx h).trans h'
  have hX : Header x r n :=
    ⟨(same _ (by decide) rfl).trans hV.one,(same _ (by decide) rfl).trans hV.rows,
      (same _ (by decide) rfl).trans hV.cols,(same _ (by decide) rfl).trans hV.left,
      (same _ (by decide) rfl).trans hV.start⟩
  rw [Nat.zero_add] at hC
  obtain ⟨h₁,h₂⟩ := current_layout hX hC hfit
  have hPow : Exec (block (Prepare.power d)) u (d+1) v := by
    have hE := block_exec (Prepare.power d) u
    rw [Prepare.power_length] at hE
    exact hE
  rw [show d+23+4*n.log2=9+((d+1)+(2+((4*n.log2+1)+10))) by omega]
  refine ⟨_,Exec.seq (block_exec Cold.boot s) (Exec.seq hPow (Exec.seq (block_exec logInit v)
    (Exec.seq hx (block_exec keysLayout x)))),h₁,h₂,hX.one,?_,hm.trans hmem⟩
  change x.reg 5 = _
  rw [same _ (by decide) rfl,hW,hd]

theorem layout_room {W : ℕ} (hn : 0 < n) (h : scratch r n+(n+2)^(d+6) < 2^b)
    (hnr : r ≤ n) (hw : W=(n+2)^d) (hb : 1<b) :
    Room (layout r n) b n (base n) ∧ KeyRoom (layout r n) b n W := by
  have hcap : 7*n ≤ (n+2)^(d+6) := by
    have h₀ : 7*n ≤ (n+2)^2 := by nlinarith [sq_nonneg ((n:ℤ)-2)]
    have h₁ : 7*n ≤ (n+2)^2 * (n+2)^4 :=
      h₀.trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [←Nat.pow_add] at h₁
    exact h₁.trans (Nat.pow_le_pow_right (by omega) (by omega : 2+4≤d+6))
  have hh := base_le hn
  have hW : 1 ≤ W := by rw [hw];exact Nat.one_le_pow _ _ (by omega)
  have hw' : 3*W ≤ (n+2)^(d+6) := by
    rw [hw]
    have he := Nat.mul_le_mul_right ((n+2)^d) (show 3≤n+2 by omega)
    rw [mul_comm (n+2),←pow_succ] at he
    exact he.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hf : (layout r n).keys+n < 2^b := by unfold layout;dsimp only;omega
  have hp : 2*W+1 < 2^b := by omega
  exact ⟨⟨Or.inl le_rfl,by simp only [layout];omega,le_rfl,le_rfl,hf,Nat.two_pow_pos _,
      hb.trans Nat.lt_two_pow_self⟩,
    ⟨by simp only [layout];unfold scratch right left;omega,by simp only [layout];omega,hf,hp,hb⟩⟩

end WMI.Cost.Radix

