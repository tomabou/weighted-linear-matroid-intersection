import WMI.CostFirst

/-!
# Singleton endpoints and explicit basis slots

Immediately after the ordinary endpoint table we write the r pairs of
singleton keys, followed by the two length-r basis arrays. Thus the
adjustment pass can scan *one contiguous array* of 2(n+2r) endpoints.
The basis arrays are distinct: at the first step both have label n+r+i
at slot i. There is no equality assumption on their subsequent orders.
The right tape stores oriented price −y, hence −1 initially.
-/

namespace WMI.Cost.Slots

open WMI.RAM WMI.Contract WMI.Cold

variable {b r n j k : ℕ} {s t start : State b}

def base (r n : ℕ) := scratch r n + 11*(n+r)

/-- Reuse the ten-store primitive with key block *before* the two arrays.
Here the wt and flag pointers are respectively the left and right basis. -/
def layout (r n : ℕ) : Double.Layout :=
  let p := base r n
  ⟨0, p+8*r, p+8*r+r, p⟩

def leftKey : Adjust.Entry := ⟨⟨1,1,false⟩,0⟩
def rightKey : Adjust.Entry := ⟨⟨-1,0,false⟩,0⟩

structure Slot (s : State b) (r n j : ℕ) : Prop where
  lhs : (s.mem (word b (base r n+8*r+j))).val = n+r+j
  rhs : (s.mem (word b (base r n+8*r+r+j))).val = n+r+j
  left : Adjust.At s (base r n+8*j) leftKey
  right : Adjust.At s (base r n+8*j+4) rightKey

structure Prefix (start s : State b) (r n j : ℕ) : Prop where
  ready : Double.Ready s (layout r n) 0 j r
  l : s.reg 220 = word b (n+r+j)
  rgt : s.reg 223 = word b (n+r+j)
  lp : s.reg 221 = Signed.enc b 1
  rp : s.reg 222 = Signed.enc b (-1)
  done : ∀ i<j, Slot s r n i
  frame : ∀ z : Word b, z.val < base r n → s.mem z = start.mem z

def setup : List Op :=
  [.lit 177 0, .lit 175 1, .lit 176 4, .load 171 177, .load 180 175,
   .alu .add 220 180 171, .mov 223 220,
   .lit 181 2, .alu .add 182 181 180, .alu .mul 183 171 180,
   .alu .add 182 182 183, .alu .add 182 182 183,
   .lit 184 11, .alu .mul 184 184 220, .alu .add 174 182 184,
   .lit 185 8, .alu .mul 185 185 171, .alu .add 172 174 185, .alu .add 173 172 171,
   .lit 209 0, .lit 210 0, .lit 221 1, .alu .sub 222 177 175]

def nextLabel : List Op := [.alu .add 220 220 175, .alu .add 223 223 175]
def body := Cmd.seq (block Double.save) (block nextLabel)
def code := Cmd.seq (block setup) (.loop 171 body)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

theorem begin_pass (h₀ : s.mem (word b 0) = word b r) (h₁ : s.mem (word b 1) = word b n) :
    Prefix s (execute setup s) r n 0 := by
  have hl : Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)) = word b (n+r) := by
    rw [h₁,h₀,add]
  have ha : Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)) = word b (r*n) := by
    rw [h₁,h₀,mul]
  have hs : (execute setup s).reg 182 = word b (scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
        (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
        (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))) = _
    rw [ha,h₁,add,add,add]; rfl
  have hkey : (execute setup s).reg 174 = word b (base r n) := by
    change Bin.eval .add ((execute setup s).reg 182)
      (Bin.eval .mul (word b 11) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)))) = _
    rw [hl,hs,mul,add]; rfl
  have hw : (execute setup s).reg 172 = word b (base r n+8*r) := by
    change Bin.eval .add ((execute setup s).reg 174)
      (Bin.eval .mul (word b 8) (s.mem (word b 0))) = _
    rw [hkey,h₀,mul,add]
  have hf : (execute setup s).reg 173 = word b (base r n+8*r+r) := by
    change Bin.eval .add ((execute setup s).reg 172) (s.mem (word b 0)) = _
    rw [hw,h₀,add]
  refine ⟨⟨h₀,hw,hf,hkey,rfl,?_,rfl,rfl,rfl⟩,hl,hl,(Signed.enc_one b).symm,?_,?_,
    fun _ _ => rfl⟩
  · exact Nat.zero_mod _
  · change Bin.eval .sub (word b 0) (word b 1) = _
    rw [← Signed.enc_zero, ← Signed.enc_one,Signed.sub]
    rfl
  · intro i hi; omega

theorem space (h : base r n + 10*r < 2^b) :
    n+r+r < 2^b ∧ 2 < 2^b := by
  unfold base scratch right left at h
  omega

def update (s : State b) := execute nextLabel (execute Double.save s)

theorem write (pre : Prefix start s r n j)
    (h : base r n + 10*r < 2^b) (hj : j < r) (z : ℕ) (hz : z < 2^b) :
    (update s).mem (word b z) =
      if z = base r n+8*j+7 then word b 0 else
      if z = base r n+8*j+6 then word b 0 else
      if z = base r n+8*j+5 then word b 0 else
      if z = base r n+8*j+4 then Signed.enc b (-1) else
      if z = base r n+8*j+3 then word b 0 else
      if z = base r n+8*j+2 then word b 0 else
      if z = base r n+8*j+1 then word b 1 else
      if z = base r n+8*j then Signed.enc b 1 else
      if z = base r n+8*r+r+j then word b (n+r+j) else
      if z = base r n+8*r+j then word b (n+r+j) else s.mem (word b z) := by
  change (execute Double.save s).mem (word b z) = _
  rw [Double.save_mem pre.ready]
  simp (disch := omega) only [Double.written,layout,Fin.ext_iff,word_exact,pre.l,pre.rgt,pre.lp,pre.rp]

theorem one (pre : Prefix start s r n j) (h : base r n + 10*r < 2^b) (hj : j < r) :
    Exec body s 24 (update s) ∧ Prefix start (update s) r n (j+1) := by
  obtain ⟨hn,ht⟩ := space h
  have hp : Signed.Fits b 1 := ht
  have hm : Signed.Fits b (-1) := ht
  have g := Double.advance pre.ready hj (by omega)
  refine ⟨Exec.seq (block_exec Double.save s) (block_exec nextLabel _),
    ⟨g.remaining,g.weight,g.flag,g.key,g.objective,g.bit,g.one,g.four,g.zero⟩,
    ?_,?_,pre.lp,pre.rp,?_,?_⟩
  · change Bin.eval .add (s.reg 220) (s.reg 175) = _
    rw [pre.l,pre.ready.one,add,Nat.add_assoc]
  · change Bin.eval .add (s.reg 223) (s.reg 175) = _
    rw [pre.rgt,pre.ready.one,add,Nat.add_assoc]
  · intro i hi
    by_cases he : i=j
    · subst i
      refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
      all_goals
        rw [write pre h hj _ (by omega)]
        simp (disch := omega) only [ite_true,ite_eq_right,Signed.exact_decode hp,
          Signed.exact_decode hm,word_exact]
      all_goals rfl
    · have prior := pre.done i (by omega)
      refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
      all_goals
        rw [write pre h hj _ (by omega)]
        simp (disch := omega) only [ite_eq_right]
      · exact prior.lhs
      · exact prior.rhs
      · exact prior.left.price
      · exact prior.left.priority
      · exact prior.left.distance
      · exact prior.left.edited
      · exact prior.right.price
      · exact prior.right.priority
      · exact prior.right.distance
      · exact prior.right.edited
  · intro z hz
    have he := write pre h hj z.val z.isLt
    rw [word_round] at he
    simpa (disch := omega) only [ite_eq_right,pre.frame z hz] using he

theorem scan (pre : Prefix start s r n j) (h : base r n+10*r < 2^b) (hk : j+k=r) :
    ∃ t, Exec (.loop 171 body) s (26*k+1) t ∧ Prefix start t r n r := by
  induction k generalizing s j with
  | zero =>
    have he : j=r := by omega
    subst j
    have hc : s.reg 171 = word b 0 := by rw [pre.ready.remaining,Nat.sub_self]
    exact ⟨s,Exec.stop hc, pre⟩
  | succ k ih =>
    have hn : s.reg 171 ≠ word b 0 := by
      intro hx
      have hv := congrArg Fin.val hx
      rw [pre.ready.remaining,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨he,post⟩ := one pre h (by omega)
    obtain ⟨t,ht,done⟩ := ih post (by omega)
    rw [show 26*(k+1)+1 = 1+24+1+(26*k+1) by omega]
    exact ⟨t, Exec.more hn he ht, done⟩

theorem execution (h₀ : s.mem (word b 0) = word b r) (h₁ : s.mem (word b 1) = word b n)
    (h : base r n+10*r < 2^b) :
    ∃ t, Exec code s (26*r+24) t ∧ Prefix s t r n r := by
  obtain ⟨t,ht,hp⟩ := scan (begin_pass h₀ h₁) h (Nat.zero_add r)
  rw [show 26*r+24 = 23+(26*r+1) by omega]
  exact ⟨t,Exec.seq (block_exec setup s) ht,hp⟩

def endpoints : ℕ → List Adjust.Entry
  | 0 => []
  | m+1 => leftKey :: rightKey :: endpoints m

theorem endpoints_length (r : ℕ) : (endpoints r).length = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [endpoints,ih,Nat.mul_add]

theorem tape (h : ∀ j<r, Slot s r n j) (hk : j+k=r) :
    Adjust.Tape s (base r n+8*j) (endpoints k) := by
  induction k generalizing j with
  | zero => trivial
  | succ k ih =>
    rw [endpoints]
    have v := h j (by omega)
    refine ⟨v.left,v.right,?_⟩
    rw [show base r n+8*j+4+4 = base r n+8*(j+1) by omega]
    exact ih (by omega)

theorem append_tape {p : ℕ} {xs ys : List Adjust.Entry} (h₁ : Adjust.Tape s p xs)
    (h₂ : Adjust.Tape s (p+4*xs.length) ys) : Adjust.Tape s p (xs++ys) := by
  induction xs generalizing p with
  | nil => exact h₂
  | cons x xs ih =>
    rw [List.length_cons,show p+4*(xs.length+1) = p+4+4*xs.length by omega] at h₂
    exact ⟨h₁.1,ih h₁.2 h₂⟩

end WMI.Cost.Slots

