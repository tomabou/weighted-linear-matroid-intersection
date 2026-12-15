import WMI.CostRadixSchedule

/-!
# Encode original signed weights for descending radix order

Each cold weight uses the existing sign-magnitude codec. The bytecode
computes W−w as an unsigned key and writes original indices in ascending
order. It never scans matrix entries. The ordering of equal weights is
therefore stable in original index order.
-/
namespace WMI.Cost.Radix
open WMI.RAM WMI.Contract WMI.Cold

variable {F : Type} {r n W b i k : ℕ} {a : Problem F r n} {P : Layout}
variable {s t start : State b}

def bias (W : ℕ) (w : ℤ) : ℕ := ((W:ℤ)-w).toNat

theorem bias_cast {w : ℤ} (h : w.natAbs ≤ W) : (bias W w:ℤ) = (W:ℤ)-w := by
  unfold bias
  exact Int.toNat_of_nonneg (by omega)

theorem bias_bound {w : ℤ} (h : w.natAbs ≤ W) : bias W w ≤ 2*W := by
  have h' := bias_cast h
  omega

theorem bias_order {x y : ℤ} (hx : x.natAbs ≤ W) (hy : y.natAbs ≤ W) :
    bias W x ≤ bias W y ↔ y ≤ x := by
  have h₁ := bias_cast hx
  have h₂ := bias_cast hy
  omega

def make : List Op :=
  [.load 161 155,.alu .band 162 161 201,.alu .shr 161 161 201,
   .alu .sub 163 5 161,.alu .mul 162 162 161,.alu .add 162 162 162,.alu .add 163 163 162,
   .store 154 163,.store 153 156,.alu .add 153 153 201,.alu .add 154 154 201,
   .alu .add 155 155 201,.alu .add 156 156 201,.alu .sub 157 157 201]
def ready : List Op := [.mov 153 132,.mov 154 135,.lit 155 2,.lit 156 0,.mov 157 131]
def encodeCmd := Cmd.seq (block ready) (.loop 157 (block make))

structure InputKeys (s : State b) (P : Layout) (W : ℕ) (a : Problem F r n) : Prop where
  one : s.reg 201 = word b 1
  bound : s.reg 5 = word b W
  src : s.reg 132 = word b P.src
  keys : s.reg 135 = word b P.keys
  count : s.reg 131 = word b n
  original : ∀ j : Fin n, s.mem (word b (2+j.val)) = word b (encodeInt (a.weight j))
  weights : ∀ j, (a.weight j).natAbs ≤ W

structure KeyRoom (P : Layout) (b n W : ℕ) : Prop where
  original : 2+n ≤ P.src
  separate : P.src+n ≤ P.keys
  area : P.keys+n < 2^b
  fit : 2*W+1 < 2^b
  bits : 1 < b

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.mul_mod]

private theorem sub {x y : ℕ} (h : x ≤ y) (hf : y < 2^b) :
    Bin.eval .sub (word b y) (word b x) = word b (y-x) := by
  apply Fin.ext
  rw [Bin.eval,word_exact hf,word_exact (h.trans_lt hf),word_val,
    show y+2^b-x=y-x+2^b by omega,Nat.add_mod_right,word_val]

theorem key_word {w : ℤ} (h : w.natAbs ≤ W) (hf : 2*W+1<2^b) (hb : 1<b) :
    let src := word b (encodeInt w)
    let m := Bin.eval .shr src (word b 1)
    let z := Bin.eval .band src (word b 1)
    let A := Bin.eval .sub (word b W) m
    let C := Bin.eval .mul z m
    Bin.eval .add A (Bin.eval .add C C) = word b (bias W w) := by
  intro src m z A C
  have hx : encodeInt w < 2^b := by
    have hh := encodeInt_le w
    omega
  have hone : 1 < 2^b := by omega
  have hm : m = word b w.natAbs := by
    unfold m src
    rw [Bin.eval,word_exact hx,word_exact hone,ite_eq_left hb,Nat.shiftRight_eq_div_pow]
    congr 1
    unfold encodeInt
    split <;> omega
  have hz : z = word b (if w<0 then 1 else 0) := by
    unfold z src
    rw [Bin.eval,word_exact hx,word_exact hone,Nat.and_one_is_mod]
    congr 1
    unfold encodeInt
    split <;> omega
  unfold A C
  rw [hm,hz,sub h (by omega),mul,add,add]
  congr 1
  have hh := bias_cast h
  split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

def Untouched (s t : State b) (P : Layout) (n : ℕ) : Prop :=
  ∀ z : Word b, (z.val<P.src ∨ P.src+n≤z.val) → (z.val<P.keys ∨ P.keys+n≤z.val) →
    t.mem z = s.mem z

structure Encoding (start s : State b) (P : Layout) (W : ℕ) (a : Problem F r n) (i : ℕ) : Prop where
  one : s.reg 201 = word b 1
  bound : s.reg 5 = word b W
  labelPtr : s.reg 153 = word b (P.src+i)
  keyPtr : s.reg 154 = word b (P.keys+i)
  readPtr : s.reg 155 = word b (2+i)
  label : s.reg 156 = word b i
  remain : s.reg 157 = word b (n-i)
  original : ∀ j : Fin n, s.mem (word b (2+j.val)) = word b (encodeInt (a.weight j))
  weights : ∀ j, (a.weight j).natAbs ≤ W
  labels : ∀ j < i, s.mem (word b (P.src+j)) = word b j
  keys : ∀ (j : Fin n), j.val < i → s.mem (word b (P.keys+j.val)) = word b (bias W (a.weight j))
  frame : Untouched start s P n

theorem encoded (h : Encoding start s P W a i) (room : KeyRoom P b n W) (hi : i<n) :
    (execute make s).reg 163 = word b (bias W (a.weight ⟨i,hi⟩)) := by
  let w := a.weight ⟨i,hi⟩
  let z := s.mem (s.reg 155)
  let u := Bin.eval .shr z (s.reg 201)
  let v := Bin.eval .band z (s.reg 201)
  change Bin.eval .add (Bin.eval .sub (s.reg 5) u) (Bin.eval .add (Bin.eval .mul v u) (Bin.eval .mul v u)) = _
  have he : z = word b (encodeInt w) := by
    dsimp only [z];rw [h.readPtr];exact h.original ⟨i,hi⟩
  dsimp only [u,v]
  rw [he,h.bound,h.one]
  exact key_word (h.weights ⟨i,hi⟩) room.fit room.bits

theorem after_store (h : Encoding start s P W a i) (room : KeyRoom P b n W) (hi : i<n) (z : Word b) :
    (execute make s).mem z =
      if z=word b (P.src+i) then word b i else
        if z=word b (P.keys+i) then word b (bias W (a.weight ⟨i,hi⟩)) else s.mem z := by
  change (if z=s.reg 153 then s.reg 156 else if z=s.reg 154 then (execute make s).reg 163 else s.mem z) = _
  rw [h.labelPtr,h.label,h.keyPtr,encoded h room hi]

theorem advance_keys (h : Encoding start s P W a i) (room : KeyRoom P b n W) (hi : i<n) :
    Encoding start (execute make s) P W a (i+1) := by
  have ho := room.original
  have hs := room.separate
  have hk := room.area
  have hh (z : Word b) (h₀ : z.val ≠ P.src+i) (h₁ : z.val ≠ P.keys+i) :
      (execute make s).mem z = s.mem z := by
    rw [after_store h room hi]
    simp (disch := omega) only [Fin.ext_iff,word_exact,ite_eq_right]
  refine ⟨h.one,h.bound,?_,?_,?_,?_,?_,?_,h.weights,?_,?_,?_⟩
  · change Bin.eval .add (s.reg 153) (s.reg 201) = _
    rw [h.labelPtr,h.one,add,Nat.add_assoc]
  · change Bin.eval .add (s.reg 154) (s.reg 201) = _
    rw [h.keyPtr,h.one,add,Nat.add_assoc]
  · change Bin.eval .add (s.reg 155) (s.reg 201) = _
    rw [h.readPtr,h.one,add,Nat.add_assoc]
  · change Bin.eval .add (s.reg 156) (s.reg 201) = _
    rw [h.label,h.one,add]
  · change Bin.eval .sub (s.reg 157) (s.reg 201) = _
    rw [h.one]
    have hr : (s.reg 157).val = n-i-1+1 := by rw [h.remain,word_exact (by omega)];omega
    apply Fin.ext
    rw [WMI.Cost.Digit.dec hr,word_exact (by omega)]
    omega
  · intro j
    rw [hh _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega),h.original]
  · intro j hj
    by_cases he : j=i
    · subst j
      rw [after_store h room hi,ite_eq_left rfl]
    · rw [hh _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
      exact h.labels j (by omega)
  · intro j hj
    by_cases he : j.val=i
    · have he' : j=⟨i,hi⟩ := Fin.ext he
      subst j
      have hn : word b (P.keys+i) ≠ word b (P.src+i) := by
        intro he
        have hv := congrArg Fin.val he
        rw [word_exact (by omega),word_exact (by omega)] at hv
        omega
      rw [after_store h room hi,ite_eq_right hn,ite_eq_left rfl]
    · rw [hh _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
      exact h.keys j (by omega)
  · intro z h₀ h₁
    exact (hh z (by omega) (by omega)).trans (h.frame z h₀ h₁)

theorem scan_keys (h : Encoding start s P W a i) (room : KeyRoom P b n W) (hk : i+k=n) :
    ∃ t, Exec (.loop 157 (block make)) s (16*k+1) t ∧ Encoding start t P W a n := by
  induction k generalizing s i with
  | zero =>
    have he : i=n := by omega
    subst i
    exact ⟨s,Exec.stop (by rw [h.remain,Nat.sub_self]),h⟩
  | succ k ih =>
    have hf := room.area
    have hn : s.reg 157 ≠ word b 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [h.remain,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨t,ht,hs⟩ := ih (advance_keys h room (by omega)) (by omega)
    rw [show 16*(k+1)+1 = 1+14+1+(16*k+1) by omega]
    exact ⟨t,Exec.more hn (block_exec make _) ht,hs⟩

theorem encode_execution (h : InputKeys s P W a) (room : KeyRoom P b n W) :
    ∃ t, Exec encodeCmd s (16*n+6) t ∧ Encoding s t P W a n := by
  have pre : Encoding s (execute ready s) P W a 0 :=
    ⟨h.one,h.bound,h.src,h.keys,rfl,rfl,h.count,h.original,h.weights,
      fun _ hi => False.elim (by omega),fun _ hi => False.elim (by omega),fun _ _ _ => rfl⟩
  obtain ⟨t,ht,hs⟩ := scan_keys pre room (Nat.zero_add _)
  rw [show 16*n+6=5+(16*n+1) by omega]
  exact ⟨t,Exec.seq (block_exec ready _) ht,hs⟩

end WMI.Cost.Radix

