import WMI.CostScaling
import WMI.Cold

/-!
# Cold-start weight preparation

The code reads the original signed weights and writes every scaled
original and dummy weight at the first scratch address. It uses the valid
upper bound W=(n+2)^d, rather than an extra pass to find the observed
maximum. A fixed d gives a fixed program, independent of n and r.
-/
namespace WMI.Cost.Prepare
open WMI.RAM WMI.Contract WMI.Cold

def power : ℕ → List Op
  | 0 => [.lit 5 1]
  | d+1 => power d ++ [.alu .mul 5 5 205]

/-- 0: remaining slots; 1: remaining original weights; 2,3: pointers;
4: rank plus one; 5: encoded negative scaled penalty; 6,7: temporaries. -/
def setup : List Op :=
  [.alu .add 0 204 203, .mov 1 204, .mov 2 202, .mov 3 207, .alu .add 4 203 201,
   .alu .mul 5 5 203, .alu .add 5 5 5, .alu .add 5 5 201, .alu .mul 5 5 4,
   .alu .add 5 5 5, .alu .add 5 5 201]

def original : List Op :=
  [.load 6 2, .alu .band 7 6 201, .alu .shr 6 6 201, .alu .mul 6 6 4,
   .alu .add 6 6 6, .alu .add 6 6 7, .alu .sub 1 1 201]

def dummy : List Op := [.mov 6 5]

def commit : List Op :=
  [.store 3 6, .alu .add 2 2 201, .alu .add 3 3 201, .alu .sub 0 0 201]

def select : Cmd := .branch 1 (block original) (block dummy)
def body : Cmd := .seq select (block commit)
def code (d : ℕ) : Cmd :=
  .seq (block (boot ++ power d ++ setup)) (.loop 0 body)

variable {F : Type} {q b n r d : ℕ}

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

private theorem dec {m : ℕ} (hm : m < 2^b) (hp : 0 < m) :
    Bin.eval .sub (word b m) (word b 1) = word b (m-1) := by
  apply Fin.ext
  cases m with
  | zero => omega
  | succ i =>
    rw [Digit.dec (word_exact hm), Nat.succ_sub_one, word_exact (by omega)]

private theorem nz {m : ℕ} (hm : m < 2^b) (hp : 0 < m) : word b m ≠ word b 0 := by
  intro he
  have h := congrArg Fin.val he
  rw [word_exact hm, word_val, Nat.zero_mod] at h
  omega

theorem scale_signed {x : ℤ} (h : encodeInt x < 2^b) (hb : 1 < b) (r : ℕ) :
    let w := word b (encodeInt x)
    let neg := Bin.eval .band w (word b 1)
    let m := Bin.eval .mul (Bin.eval .shr w (word b 1)) (word b (r+1))
    Bin.eval .add (Bin.eval .add m m) neg = word b (encodeInt (((r:ℤ)+1)*x)) := by
  intro w neg m
  have hone : 1 < 2^b := by exact (show 1 ≤ b by omega).trans_lt Nat.lt_two_pow_self
  have hn : neg = word b (if x < 0 then 1 else 0) := by
    unfold neg w
    rw [Bin.eval, word_exact h, word_exact hone, Nat.and_one_is_mod]
    congr 1
    unfold encodeInt; split <;> omega
  have hs : Bin.eval .shr w (word b 1) = word b x.natAbs := by
    unfold w
    rw [Bin.eval, word_exact h, word_exact hone, ite_eq_left hb, Nat.shiftRight_eq_div_pow]
    congr 1
    unfold encodeInt; split <;> omega
  unfold m
  rw [hs, hn, mul, add, add]
  have he : ((r:ℤ)+1) * x < 0 ↔ x < 0 := by
    constructor
    · intro hx
      by_contra! hn'
      exact (not_lt_of_ge (mul_nonneg (by positivity) hn')) hx
    · exact mul_neg_of_pos_of_neg (by positivity)
  unfold encodeInt
  simp only [he]
  rw [Int.natAbs_mul, show ((r:ℤ)+1).natAbs = r+1 by omega,
    Nat.mul_comm x.natAbs (r+1), two_mul]

def penaltyWord (r W : ℕ) := 2*goalBound r W + 1

theorem penalty_exact (r W : ℕ) :
    penaltyWord r W = encodeInt (((r:ℤ)+1)*(-(2*(r:ℤ)*W+1))) := by
  unfold penaltyWord encodeInt
  rw [dummy_bound, ite_eq_left (by exact mul_neg_of_pos_of_neg (by positivity) (by
    exact neg_neg_of_pos (by positivity)))]

def target (a : Problem F r n) (d i : ℕ) :=
  if h : i < n then encodeInt (((r:ℤ)+1)*a.weight ⟨i,h⟩)
  else penaltyWord r ((n+2)^d)

theorem power_length (d : ℕ) : (power d).length = d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [power, ih]

variable {e : F → Fin q} {a : Problem F r n} {s : State b} {i : ℕ}

theorem power_correct (h : Ready e a s) (d : ℕ) :
    Ready e a (execute (power d) s) ∧
      (execute (power d) s).reg 5 = word b ((n+2)^d) := by
  induction d with
  | zero =>
    exact ⟨⟨h.memory,h.zero,h.one,h.two,h.rows,h.cols,h.baseL,h.baseR,h.work,h.area⟩, by
      rw [pow_zero]; rfl⟩
  | succ d ih =>
    obtain ⟨ht,hp⟩ := ih
    rw [power, execute_append]
    refine ⟨⟨ht.memory,ht.zero,ht.one,ht.two,ht.rows,ht.cols,ht.baseL,ht.baseR,ht.work,ht.area⟩, ?_⟩
    change Bin.eval .mul ((execute (power d) s).reg 5) ((execute (power d) s).reg 205) = _
    rw [hp, ht.baseL, mul, pow_succ, left, Nat.add_comm 2 n]

/-- The untouched prefix is the entire original input and the suffix
past the current write pointer remains unchanged as well. -/
structure Inv (e : F → Fin q) (a : Problem F r n) (d i : ℕ) (s : State b) : Prop where
  remaining : s.reg 0 = word b (n+r-i)
  ordinary : s.reg 1 = word b (n-i)
  src : s.reg 2 = word b (2+i)
  dst : s.reg 3 = word b (scratch r n+i)
  scale : s.reg 4 = word b (r+1)
  pad : s.reg 5 = word b (penaltyWord r ((n+2)^d))
  one : s.reg 201 = word b 1
  frame : ∀ z : Word b, z.val < scratch r n ∨ scratch r n+i ≤ z.val →
    s.mem z = (Contract.initial (inputWords e a)).mem z
  done : ∀ j < i, s.mem (word b (scratch r n+j)) = word b (target a d j)

theorem begin_inv (h : Ready e a s) (hp : s.reg 5 = word b ((n+2)^d)) :
    Inv e a d 0 (execute setup s) := by
  have hscale : Bin.eval .add (s.reg 203) (s.reg 201) = word b (r+1) := by
    rw [h.rows, h.one, add]
  refine ⟨?_, h.cols, h.two, h.work, hscale, ?_, h.one, fun z _ => congrFun h.memory z, by
    intro j hj; omega⟩
  · change Bin.eval .add (s.reg 204) (s.reg 203) = _
    rw [h.cols,h.rows,add]; rfl
  · let z := Bin.eval .mul (s.reg 5) (s.reg 203)
    let w := Bin.eval .mul (Bin.eval .add (Bin.eval .add z z) (s.reg 201))
      (Bin.eval .add (s.reg 203) (s.reg 201))
    change Bin.eval .add (Bin.eval .add w w) (s.reg 201) = _
    unfold w z
    rw [hscale, hp, h.rows, h.one, mul, add, add, mul, add, add]
    unfold penaltyWord goalBound
    exact congrArg (word b) (by ring)

structure Fits (a : Problem F r n) (b : ℕ) : Prop where
  bits : 1 < b
  space : scratch r n + (n+r) < 2^b
  inputs : ∀ j, encodeInt (a.weight j) < 2^b

theorem Fits.count (h : Fits a b) : n+r < 2^b := by have := h.space; omega

theorem source_word (hi : i < n) (h : Inv e a d i s) (hf : Fits a b) :
    s.mem (s.reg 2) = word b (encodeInt (a.weight ⟨i,hi⟩)) := by
  have hspace := hf.space
  have hs : 2+i < scratch r n := by unfold scratch right left; omega
  have hz := word_exact (show 2+i < 2^b by omega)
  rw [h.src, h.frame _ (Or.inl (by rw [hz]; exact hs))]
  change word b (((inputWords e a)[(word b (2+i)).val]?).getD 0) = _
  rw [hz, weight_cell e a ⟨i,hi⟩]; rfl

/-- State after computing a value but before committing the store. -/
structure Pending (e : F → Fin q) (a : Problem F r n) (d i : ℕ) (s : State b) : Prop where
  remaining : s.reg 0 = word b (n+r-i)
  ordinary : s.reg 1 = word b (n-(i+1))
  src : s.reg 2 = word b (2+i)
  dst : s.reg 3 = word b (scratch r n+i)
  scale : s.reg 4 = word b (r+1)
  pad : s.reg 5 = word b (penaltyWord r ((n+2)^d))
  ready : s.reg 6 = word b (target a d i)
  one : s.reg 201 = word b 1
  frame : ∀ z : Word b, z.val < scratch r n ∨ scratch r n+i ≤ z.val →
    s.mem z = (Contract.initial (inputWords e a)).mem z
  done : ∀ j < i, s.mem (word b (scratch r n+j)) = word b (target a d j)

theorem Inv.pick (h : Inv e a d i s) (hf : Fits a b) :
    ∃ t, Exec select s (if i < n then 9 else 2) t ∧ Pending e a d i t := by
  have hcnt := hf.count
  by_cases hi : i < n
  · rw [ite_eq_left hi]
    have hne : s.reg 1 ≠ word b 0 := by rw [h.ordinary]; exact nz (by omega) (by omega)
    refine ⟨execute original s, Exec.yes hne (block_exec original s),
      h.remaining, ?_, h.src, h.dst, h.scale, h.pad, ?_, h.one, h.frame, h.done⟩
    · change Bin.eval .sub (s.reg 1) (s.reg 201) = _
      rw [h.ordinary, h.one, dec (by omega) (by omega), Nat.sub_sub]
    · let w := s.mem (s.reg 2)
      let z := Bin.eval .mul (Bin.eval .shr w (s.reg 201)) (s.reg 4)
      change Bin.eval .add (Bin.eval .add z z) (Bin.eval .band w (s.reg 201)) = _
      unfold z w target
      rw [dite_eq_left hi, source_word hi h hf, h.one, h.scale]
      exact scale_signed (hf.inputs _) hf.bits r
  · rw [ite_eq_right hi]
    have hze : s.reg 1 = word b 0 := by rw [h.ordinary, Nat.sub_eq_zero_of_le (by omega)]
    refine ⟨execute dummy s, Exec.no hze (block_exec dummy s),
      h.remaining, ?_, h.src, h.dst, h.scale, h.pad, ?_, h.one, h.frame, h.done⟩
    · rw [Nat.sub_eq_zero_of_le (show n ≤ i+1 by omega)]
      exact hze
    · rw [target, dite_eq_right hi]
      exact h.pad

theorem Pending.store (h : Pending e a d i s) (hf : Fits a b) (hi : i < n+r) :
    Inv e a d (i+1) (execute commit s) := by
  have hcnt := hf.count
  have hs := hf.space
  have hx : (s.reg 3).val = scratch r n+i := h.dst ▸ word_exact (by omega)
  refine ⟨?_, h.ordinary, ?_, ?_, h.scale, h.pad, h.one, ?_, ?_⟩
  · change Bin.eval .sub (s.reg 0) (s.reg 201) = _
    rw [h.remaining, h.one, dec (by omega) (by omega), Nat.sub_sub]
  · change Bin.eval .add (s.reg 2) (s.reg 201) = _
    rw [h.src, h.one, add, Nat.add_assoc]
  · change Bin.eval .add (s.reg 3) (s.reg 201) = _
    rw [h.dst, h.one, add, Nat.add_assoc]
  · intro z hz
    have hne : z ≠ s.reg 3 := by intro he; rw [he, hx] at hz; omega
    change (s.write (s.reg 3) (s.reg 6)).mem z = _
    exact (State.write_ne s _ hne).trans (h.frame z (by omega))
  · intro j hj
    change (s.write (s.reg 3) (s.reg 6)).mem (word b (scratch r n+j)) = _
    by_cases he : j = i
    · subst j; rw [← h.dst, State.write_eq, h.ready]
    · have hne : word b (scratch r n+j) ≠ s.reg 3 := by
        intro he'
        have hh := congrArg Fin.val he'
        rw [word_exact (by omega : scratch r n+j < 2^b), hx] at hh
        omega
      exact (State.write_ne s _ hne).trans (h.done j (by omega))

theorem scan {m : ℕ} (h : Inv e a d i s) (hf : Fits a b) (hi : i+m=n+r) :
    ∃ t, Exec (.loop 0 body) s (8*m+7*(n-i)+1) t ∧ Inv e a d (n+r) t := by
  induction m generalizing i s with
  | zero =>
    have hx : s.reg 0 = word b 0 := by rw [h.remaining, Nat.sub_eq_zero_of_le (by omega)]
    have ht : 8*0 + 7*(n-i)+1 = 1 := by omega
    rw [ht]
    exact ⟨s, Exec.stop hx, (show i=n+r by omega) ▸ h⟩
  | succ m ih =>
    obtain ⟨u,hpick,hp⟩ := h.pick hf
    have hn := hf.count
    have hx : s.reg 0 ≠ word b 0 := by rw [h.remaining]; exact nz (by omega) (by omega)
    have hnext := hp.store hf (by omega)
    obtain ⟨t,ht,hfinal⟩ := ih hnext (by omega)
    have he : 8*(m+1)+7*(n-i)+1 =
        1+((if i < n then 9 else 2)+4)+1+(8*m+7*(n-(i+1))+1) := by split <;> omega
    rw [he]
    exact ⟨t, Exec.more hx (Exec.seq hpick (block_exec commit u)) ht, hfinal⟩


theorem full_run (e : F → Fin q) (a : Problem F r n) (d : ℕ) (hf : Fits a b) :
    ∃ t : State b, Exec (code d) (Contract.initial (inputWords e a))
      (d+22+15*n+8*r) t ∧ Inv e a d (n+r) t := by
  have hs := hf.space
  obtain ⟨_, start⟩ := boot_correct (b := b) e a (by omega)
  obtain ⟨hp, hz⟩ := power_correct start d
  have hinit := begin_inv hp hz
  obtain ⟨t, ht, he⟩ := scan (m := n+r) hinit hf (by omega)
  have hlen : (boot ++ power d ++ setup).length = d+21 := by
    rw [List.length_append, List.length_append, power_length,
      show setup.length = 11 by rfl, show boot.length = 9 by rfl]
    omega
  have hpre := block_exec (boot ++ power d ++ setup)
    (Contract.initial (b := b) (inputWords e a))
  rw [hlen, execute_append, execute_append] at hpre
  rw [show d+22+15*n+8*r = d+21+(8*(n+r)+7*(n-0)+1) by omega]
  exact ⟨t, Exec.seq hpre ht, he⟩

def idx : Fin n ⊕ Fin r → ℕ
  | .inl j => j.val
  | .inr i => n+i.val

def padded (a : Problem F r n) (d : ℕ) :=
  GX.scaled r (GX.penalty a.weight (((n+2)^d : ℕ):ℤ) r)

theorem target_exact (a : Problem F r n) (d : ℕ) (j : Fin n ⊕ Fin r) :
    target a d (idx j) = encodeInt (padded a d j) := by
  cases j with
  | inl j => rw [idx, target, dite_eq_left j.isLt]; rfl
  | inr i =>
    rw [idx, target, dite_eq_right (by omega : ¬ n+i.val < n), penalty_exact]; rfl

theorem padded_bound (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) (hr : 0 < r)
    (j : Fin n ⊕ Fin r) : (padded a d j).natAbs ≤ goalBound r ((n+2)^d) := by
  cases j with
  | inl j => exact label_bound (hw j) hr
  | inr i => exact (dummy_bound r ((n+2)^d)).le

theorem output_fit (hf : scratch r n+(n+2)^(d+6) < 2^b)
    (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) (hr : 0 < r) (hn : r ≤ n)
    (j : Fin n ⊕ Fin r) : encodeInt (padded a d j) < 2^b := by
  have he := (padded_bound hw hr j).trans (goal_poly hn (le_refl ((n+2)^d)))
  have ha := encodeInt_le (padded a d j)
  have hp := Nat.one_le_pow (d+3) (n+2) (by omega)
  have ht : 3*(n+2)^(d+3) ≤ (n+2)^(d+6) := by
    have h3 : 3 ≤ (n+2)^3 := (show 3 ≤ n+2 by omega).trans
      (Nat.le_self_pow (by decide) _)
    rw [Nat.mul_comm, show d+6 = d+3+3 by omega, pow_add (n+2) (d+3) 3]
    exact Nat.mul_le_mul_left _ h3
  omega

/-- Flat cold boot, both real and dummy weights, and the exact first
scratch array. The returned state is ready for digit scans. The command
text is independent of both dimensions and of the field encoding. -/
theorem cold_weights (e : F → Fin q) (a : Problem F r n) (d : ℕ)
    (hr : 0 < r) (hn : r ≤ n) (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) :
    let p := compile (code d)
    let b := wordBits (factor p q d (d+6)) n
    let data := inputWords e a
    legalCode b p ∧ data.length < 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
    ∃ t : State b,
      run p (d+23+15*n+8*r) (word b 0) (Contract.initial data) = some t ∧
      (∀ z : Word b, z.val < scratch r n ∨ scratch r n+(n+r) ≤ z.val →
        t.mem z = (Contract.initial data).mem z) ∧
      ∀ j : Fin n ⊕ Fin r,
        (t.mem (word b (scratch r n + idx j))).val = encodeInt (padded a d j) := by
  intro p b data
  obtain ⟨hlegal,hsize,hspace,hv,_⟩ := uniform e a p d (d+6) hn hw
  have hs : n+r ≤ (n+2)^(d+6) := by
    have hx : n+r ≤ (n+2)^2 := by nlinarith
    exact hx.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hfit : Fits a b := by
    refine ⟨?_, by change scratch r n + (n+r) < 2^wordBits (factor p q d (d+6)) n; omega, ?_⟩
    · have hl : 2 < 2^b := by
        unfold scratch right left at hspace
        change 2 < 2^wordBits (factor p q d (d+6)) n
        omega
      by_contra! h
      exact (not_le_of_gt hl) (Nat.pow_le_pow_right (by decide) h)
    intro j
    exact hv _ (List.mem_of_getElem? (weight_cell e a j))
  have hspan : (code d).span < 2^b := by
    have hp := hlegal.1
    unfold p at hp
    rw [compile_length] at hp
    exact Nat.lt_of_succ_lt hp
  obtain ⟨t, he, out⟩ := full_run e a d hfit
  have hlen : data.length < 2^b := by
    unfold data
    rw [hsize]
    exact (Nat.le_add_right _ _).trans_lt hspace
  refine ⟨hlegal, hlen, hv, t, ?_, out.frame, ?_⟩
  · rw [show d+23+15*n+8*r = (d+22+15*n+8*r)+1 by omega]
    exact he.run_compile hspan
  · intro j
    have hj : idx j < n+r := by cases j <;> simp only [idx] <;> omega
    rw [out.done _ hj, target_exact]
    exact word_exact (output_fit hspace hw hr hn j)

end WMI.Cost.Prepare

