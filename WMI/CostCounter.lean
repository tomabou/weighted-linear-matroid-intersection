import WMI.CostDecode

/-!
# A resident bit-loop counter

Register 190 is reserved across Reset. We reconstruct the initial bit
index by machine shifts on the first permanent dummy's encoded weight,
not by supplying the bit length as input. On subsequent iterations we
decrement the counter and forward its value to Double.
-/
namespace WMI.Cost.Counter
open WMI.RAM WMI.Contract WMI.Cold

variable {F : Type} {q r n b d i x : ℕ} {e : F → Fin q} {a : Problem F r n} {s t : State b}

def clear : List Op := Cold.boot ++
  [.alu .add 188 207 204,.load 188 188,.alu .shr 188 188 201,.alu .shr 188 188 201,.lit 190 0]
def shift : List Op := [.alu .shr 188 188 201,.alu .add 190 190 201]
def count := Cmd.seq (block clear) (.loop 188 (block shift))
def tick : List Op := [.lit 189 1,.alu .sub 190 190 189,.mov 210 190]

def cleanOp : Op → Bool
  | .store .. => true
  | .lit j _ | .mov j _ | .alu _ j _ _ | .load j _ => j != 190

def clean : Cmd → Bool
  | .skip => true
  | .op op => cleanOp op
  | .branch _ x y | .seq x y => clean x && clean y
  | .loop _ x => clean x

theorem preserved {p : Cmd} {k : ℕ} (he : Exec p s k t) (hp : clean p = true) :
    t.reg 190 = s.reg 190 := by
  induction he with
  | skip | stop => rfl
  | @op s op =>
    cases op <;> simp only [clean,cleanOp,bne_iff_ne] at hp
    all_goals first | rfl | exact State.put_ne _ _ (Ne.symm hp)
  | seq _ _ a b =>
    rw [clean,Bool.and_eq_true] at hp
    exact (b hp.2).trans (a hp.1)
  | yes _ _ a =>
    rw [clean,Bool.and_eq_true] at hp
    exact a hp.1
  | no _ _ a =>
    rw [clean,Bool.and_eq_true] at hp
    exact a hp.2
  | more _ _ _ a b =>
    exact (b hp).trans (a hp)

theorem reset_preserves {k : ℕ} (he : Exec Reset.code s k t) : t.reg 190 = s.reg 190 :=
  preserved he (by decide)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

private theorem halve {x : ℕ} (h : x < 2^b) (hb : 1 < b) :
    Bin.eval .shr (word b x) (word b 1) = word b (x/2) := by
  have h1 := hb.trans Nat.lt_two_pow_self
  rw [Bin.eval,word_exact h,word_exact h1,ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one]

theorem step (h : (s.reg 190).val = i+1) :
    ((execute tick s).reg 190).val = i ∧ ((execute tick s).reg 210).val = i ∧
    (execute tick s).mem = s.mem := ⟨Digit.dec h,Digit.dec h,rfl⟩

structure Scanning (s : State b) (x i : ℕ) : Prop where
  cnt : s.reg 190 = word b i
  one : s.reg 201 = word b 1
  rest : s.reg 188 = word b (x/2)

theorem scan (h : Scanning s x i) (hb : 1 < b) (hx : x < 2^b) :
    ∃ t, Exec (.loop 188 (block shift)) s (4*x.log2+1) t ∧
      t.reg 190 = word b (i+x.log2) ∧ t.mem = s.mem := by
  induction x using Nat.strong_induction_on generalizing i s with
  | h x ih =>
    rw [Nat.log2_def]
    by_cases hx' : 2 ≤ x
    · rw [ite_eq_left hx']
      have hne : s.reg 188 ≠ word b 0 := by
        intro he
        have hh := congrArg Fin.val he
        rw [h.rest,word_exact (by omega),word_val,Nat.zero_mod] at hh
        omega
      have hs : Scanning (execute shift s) (x/2) (i+1) := by
        refine ⟨?_,h.one,?_⟩
        · change Bin.eval .add (s.reg 190) (s.reg 201) = _
          rw [h.cnt,h.one,add]
        · change Bin.eval .shr (s.reg 188) (s.reg 201) = _
          rw [h.rest,h.one,halve (by omega) hb]
      obtain ⟨t,ht,hp,hm⟩ := ih (x/2) (by omega) hs (by omega)
      rw [show 4*((x/2).log2+1)+1 = 1+2+1+(4*(x/2).log2+1) by omega,
        show i+((x/2).log2+1)=i+1+(x/2).log2 by omega]
      exact ⟨t, Exec.more hne (block_exec shift s) ht, hp, hm⟩
    · rw [ite_eq_right hx']
      have hz : s.reg 188 = word b 0 := by rw [h.rest,show x/2=0 by omega]
      exact ⟨s,Exec.stop hz,h.cnt,rfl⟩

theorem positioned (h : Boot.Raw s e a d) (hr : 0<r) (cap : First.Capacity a b d) :
    Scanning (execute clear s) (First.top r n d) 0 := by
  have hheader : 1 < scratch r n := by unfold scratch right left; omega
  have hs := cap.prepare.space
  have h₀ : s.mem (word b 0) = word b r := by
    rw [h.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(header e a).1]
    rfl
  have h₁ : s.mem (word b 1) = word b n := by
    rw [h.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 1 < 2^b),(header e a).2]
    rfl
  have hp : (execute clear s).reg 207 = word b (scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))) (Bin.eval .mul (s.mem (word b 0))
      (s.mem (word b 1))) = _
    rw [h₀,h₁,add,mul,add,add]; rfl
  have ht := cap.endFit
  have hw : s.mem (word b (scratch r n+n)) = word b (Prepare.penaltyWord r ((n+2)^d)) := by
    apply Fin.ext
    rw [h.obj n (by omega),← First.datum_target,Prepare.target,dite_eq_right (by omega),word_exact ht]
  refine ⟨rfl,rfl,?_⟩
  change Bin.eval .shr (Bin.eval .shr (s.mem (Bin.eval .add ((execute clear s).reg 207)
      (s.mem (word b 1)))) (word b 1)) (word b 1) = _
  rw [hp,h₁,add,hw,halve ht cap.prepare.bits,halve (by omega) cap.prepare.bits]
  have he : Prepare.penaltyWord r ((n+2)^d)/2 = First.top r n d := by
    unfold Prepare.penaltyWord First.top; omega
  rw [he]

theorem execution (h : Boot.Raw s e a d) (hr : 0<r) (cap : First.Capacity a b d) :
    ∃ t, Exec count s (4*(First.top r n d).log2+15) t ∧
      (t.reg 190).val = (First.top r n d).log2 ∧ t.mem = s.mem := by
  have ht : 2*First.top r n d+1 < 2^b := cap.endFit
  obtain ⟨t,he,hv,hm⟩ := scan (positioned h hr cap) cap.prepare.bits (by omega)
  rw [show 4*(First.top r n d).log2+15=14+(4*(First.top r n d).log2+1) by omega]
  refine ⟨t,Exec.seq (block_exec clear s) he,?_,hm⟩
  rw [hv,Nat.zero_add,word_exact ((Nat.log2_le_self _).trans_lt (by omega))]

end WMI.Cost.Counter

