import WMI.CostDouble

/-!
# Original cold input through the first signed digit

A single compiled instruction sequence prepares all original and padded
weights, finds the most significant digit of the penalty magnitude by a
shift loop and executes Double on the entire tape.  No preloaded registers,
width advice or digit-position advice. The identity matching is the
mathematical initializer; no old flag or priority is read to decide a
branch in the initial Double, so those fields may start at zero. This
initializes the ordinary endpoints, not the singleton copies or dictionaries.
-/

namespace WMI.Cost.First
open WMI.RAM WMI.Contract WMI.Cold
variable {b r n d : ℕ} {s : State b}

def top (r n d : ℕ) := goalBound r ((n+2)^d)

def layout (r n : ℕ) : Double.Layout :=
  let m := n+r
  let p := scratch r n
  ⟨p,p+m,p+m+m,p+m+m+m⟩

def pointers : List Op :=
  [.lit 180 2, .alu .sub 171 2 180, .mov 172 3, .alu .add 173 172 171,
   .alu .add 174 173 171, .alu .sub 209 3 171,
   .alu .shr 178 5 201, .alu .shr 178 178 201, .lit 210 0]

def tick : List Op := [.alu .shr 178 178 201, .alu .add 210 210 201]
def locate := Cmd.loop 178 (block tick)

def code (d : ℕ) : Cmd :=
  .seq (Prepare.code d) (.seq (block pointers) (.seq locate Double.code))

def clocks (r n d : ℕ) := d+37+61*n+54*r+4*(top r n d).log2

theorem clocks_bound (hr : 0 < r) (hn : r ≤ n) (d : ℕ) :
    clocks r n d ≤ (17*d+200)*n := by
  have hs := Trace.lengthBits_le hn (d := d)
  have hL := Nat.log2_le_self (n+2)
  unfold clocks top
  unfold Trace.lengthBits logUnit at hs
  have he := Nat.mul_le_mul_left (d+3) (show (n+2).log2+1 ≤ 4*n by omega)
  have ha := Nat.mul_le_mul_left d (hr.trans_le hn)
  nlinarith

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem sub {x y : ℕ} (h : x ≤ y) (hf : y < 2^b) :
    Bin.eval .sub (word b y) (word b x) = word b (y-x) := by
  apply Fin.ext
  rw [Bin.eval, word_exact hf, word_exact (h.trans_lt hf), word_val,
    show y+2^b-x=y-x+2^b by omega, Nat.add_mod_right, word_val]

private theorem halve {x : ℕ} (h : x < 2^b) (hb : 1 < b) :
    Bin.eval .shr (word b x) (word b 1) = word b (x/2) := by
  have h1 := hb.trans Nat.lt_two_pow_self
  rw [Bin.eval,word_exact h,word_exact h1,ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one]

structure Positioned (s : State b) (r n x i : ℕ) : Prop where
  count : s.reg 171 = word b (n+r)
  current : s.reg 172 = word b (layout r n).wt
  matched : s.reg 173 = word b (layout r n).flag
  key : s.reg 174 = word b (layout r n).key
  objective : s.reg 209 = word b (scratch r n)
  one : s.reg 201 = word b 1
  rest : s.reg 178 = word b (x/2)
  idx : s.reg 210 = word b i

/-- The counter computes floor(log₂ x). -/
theorem locate_exact {x i : ℕ} (h : Positioned s r n x i) (hb : 1 < b) (hx : x < 2^b) :
    ∃ t, Exec locate s (4*x.log2+1) t ∧ Positioned t r n 0 (i+x.log2) ∧ t.mem = s.mem := by
  induction x using Nat.strong_induction_on generalizing i s with
  | h x ih =>
    rw [Nat.log2_def]
    by_cases hx' : 2 ≤ x
    · rw [ite_eq_left hx']
      have hne : s.reg 178 ≠ word b 0 := by
        intro he
        have hh := congrArg Fin.val he
        rw [h.rest,word_exact (by omega),word_val,Nat.zero_mod] at hh
        omega
      have hs : Positioned (execute tick s) r n (x/2) (i+1) := by
        refine ⟨h.count,h.current,h.matched,h.key,h.objective,h.one,?_,?_⟩
        · change Bin.eval .shr (s.reg 178) (s.reg 201) = _
          rw [h.rest,h.one,halve (by omega) hb]
        · change Bin.eval .add (s.reg 210) (s.reg 201) = _
          rw [h.idx,h.one,add]
      obtain ⟨t,ht,hp,hm⟩ := ih (x/2) (by omega) hs (by omega)
      rw [show 4*((x/2).log2+1)+1 = 1+2+1+(4*(x/2).log2+1) by omega,
        show i+((x/2).log2+1)=i+1+(x/2).log2 by omega]
      exact ⟨t, Exec.more hne (block_exec tick s) ht, hp, hm⟩
    · rw [ite_eq_right hx']
      have hz : s.reg 178 = word b 0 := by rw [h.rest,show x/2=0 by omega]
      exact ⟨s,Exec.stop hz,⟨h.count,h.current,h.matched,h.key,h.objective,h.one,hz,h.idx⟩,rfl⟩

variable {F : Type} {q : ℕ} {e : F → Fin q} {a : Problem F r n}

theorem position (h : Prepare.Inv e a d (n+r) s)
    (hf : Prepare.Fits a b) (ht : Prepare.penaltyWord r ((n+2)^d) < 2^b) :
    Positioned (execute pointers s) r n (top r n d) 0 := by
  have hs := hf.space
  have hb := hf.bits
  have hsrc : 2+(n+r)<2^b := by unfold scratch right left at hs; omega
  have hm : Bin.eval .sub (s.reg 2) (word b 2) = word b (n+r) := by
    rw [h.src,sub (by omega) hsrc,Nat.add_sub_cancel_left]
  have hn : Bin.eval .add (s.reg 3) (Bin.eval .sub (s.reg 2) (word b 2)) =
      word b (layout r n).flag := by
    rw [hm,h.dst,add]; rfl
  refine ⟨hm,h.dst,hn,?_,?_,h.one,?_,rfl⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 3) (Bin.eval .sub (s.reg 2) (word b 2)))
      (Bin.eval .sub (s.reg 2) (word b 2)) = _
    rw [hn,hm,add]; rfl
  · change Bin.eval .sub (s.reg 3) (Bin.eval .sub (s.reg 2) (word b 2)) = _
    rw [hm,h.dst,sub (by omega) hs,Nat.add_sub_cancel]
  · change Bin.eval .shr (Bin.eval .shr (s.reg 5) (s.reg 201)) (s.reg 201) = _
    rw [h.pad,h.one,halve ht hb,halve (by omega) hb]
    have he : Prepare.penaltyWord r ((n+2)^d)/2 = top r n d := by
      unfold Prepare.penaltyWord top; omega
    rw [he]

def datum (a : Problem F r n) (d j : ℕ) : Double.Item :=
  ⟨if h : j < n then ((r:ℤ)+1)*a.weight ⟨j,h⟩
    else ((r:ℤ)+1)*(-(2*(r:ℤ)*(((n+2)^d:ℕ):ℤ)+1)),
   ⟨0,1,false⟩,⟨0,0,false⟩,false⟩

theorem datum_target (a : Problem F r n) (d j : ℕ) :
    Prepare.target a d j = encodeInt (datum a d j).x := by
  unfold Prepare.target datum
  by_cases hj : j<n
  · rw [dite_eq_left hj,dite_eq_left hj]
  · rw [dite_eq_right hj,dite_eq_right hj,Prepare.penalty_exact]

theorem datum_value (a : Problem F r n) (d : ℕ) (j : Fin n ⊕ Fin r) :
    (datum a d (Prepare.idx j)).x = Prepare.padded a d j := by
  cases j with
  | inl j => unfold datum; rw [Prepare.idx,dite_eq_left j.isLt]; rfl
  | inr j => unfold datum; rw [Prepare.idx,dite_eq_right (by omega : ¬n+j.val<n)]; rfl

theorem datum_bound (hr : 0 < r) (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) (j : ℕ) :
    (datum a d j).x.natAbs ≤ top r n d := by
  unfold datum
  by_cases hj : j<n
  · rw [dite_eq_left hj]; exact label_bound (hw _) hr
  · rw [dite_eq_right hj]; exact (dummy_bound _ _).le

structure Capacity (a : Problem F r n) (b d : ℕ) : Prop where
  prepare : Prepare.Fits a b
  endFit : Prepare.penaltyWord r ((n+2)^d) < 2^b
  room : Double.Room (layout r n) b (n+r)

theorem capacity (hr : 0 < r) (hn : r ≤ n) (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d)
    (hs : scratch r n+(n+2)^(d+6) < 2^b) (hv : ∀ x ∈ inputWords e a, x < 2^b) :
    Capacity a b d := by
  have ha : 11*(n+r) ≤ (n+2)^(d+6) := by
    have h1 : n+r ≤ (n+2)^2 := by nlinarith
    have h2 : 11 ≤ (n+2)^4 := (by decide : 11 ≤ 2^4).trans (Nat.pow_le_pow_left (by omega) _)
    have h3 := Nat.mul_le_mul h2 h1
    rw [← Nat.pow_add] at h3
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hbits : 1 < b := by
    by_contra! h
    have h' : 2^b ≤ 2^1 := Nat.pow_le_pow_right (by decide) h
    rw [pow_one] at h'
    omega
  refine ⟨⟨hbits,by omega,fun j => hv _ (List.mem_of_getElem? (weight_cell e a j))⟩,?_,?_⟩
  · rw [Prepare.penalty_exact]
    exact Prepare.output_fit hs hw hr hn (.inr ⟨0,hr⟩)
  · unfold layout
    constructor <;> simp only <;> omega

theorem first_input (h : Prepare.Inv e a d (n+r) s) (cap : Capacity a b d)
    (hr : 0 < r) (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d)
    {j : ℕ} (hj : j<n+r) :
    Double.Input s (layout r n) (top r n d).log2 j (datum a d j) := by
  have hm := cap.room.key
  unfold layout at hm
  simp only at hm
  have hcnt := cap.room.space
  have ht : 2 * top r n d + 1 < 2^b := cap.endFit
  have hp := datum_bound hr hw j
  have hzero (p : ℕ) (ha : scratch r n+(n+r) ≤ p) (hb : p < 2^b) :
      s.mem (word b p) = word b 0 := by
    have hval := word_exact hb
    rw [h.frame _ (Or.inr (by rw [hval]; exact ha))]
    exact zero_region e a _ (by rw [hval]; omega)
  have hgoal : signedPrefix (datum a d j).x ((top r n d).log2+1) = 0 :=
    prefix_top (hp.trans_lt Nat.lt_log2_self)
  have htape : (s.mem (word b (scratch r n+j))).val = encodeInt (datum a d j).x := by
    rw [h.done _ hj,datum_target]
    exact word_exact ((encodeInt_le _).trans_lt (by omega))
  have htwo : 2 < 2^b := by
    have := cap.prepare.bits
    exact (by decide : 2 < 2^2).trans_le (Nat.pow_le_pow_right (by decide) this)
  refine ⟨htape,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hgoal,Signed.enc_zero]
    apply hzero <;> simp only [layout] <;> omega
  · change s.mem _ = word b 0
    apply hzero <;> simp only [layout] <;> omega
  · change s.mem _ = Signed.enc b 0
    rw [Signed.enc_zero]
    apply hzero <;> simp only [layout] <;> omega
  · change s.mem _ = Signed.enc b 0
    rw [Signed.enc_zero]
    apply hzero <;> simp only [layout] <;> omega
  · rw [hgoal]
    exact ⟨by change (0:ℤ)-1 ≤ 0-0; omega,by change (0:ℕ)<1; decide⟩
  · have hh := Step.signedPrefix_magnitude (datum a d j).x (top r n d).log2
    unfold Signed.Fits
    omega
  · exact htwo
  · exact htwo

theorem active {i : ℕ} (h : Positioned s r n 0 i)
    (room : Double.Room (layout r n) b (n+r)) (hb : 1 < b) (hi : i < b)
    (a : Problem F r n) (d : ℕ)
    (hs : ∀ j<n+r, Double.Input s (layout r n) i j (datum a d j)) :
    ∃ t, Exec Double.code s (46*(n+r)+4) t ∧
      Double.Prefix s t (layout r n) (datum a d) i (n+r) (n+r) := by
  have pre : Double.Prefix s (execute Double.setup s) (layout r n) (datum a d) i 0 (n+r) := by
    refine ⟨⟨h.count,h.current,h.matched,h.key,h.objective,?_,rfl,rfl,rfl⟩, ?_, ?_,
      fun _ _ _ _ => rfl⟩
    · change (s.reg 210).val = _
      rw [h.idx,word_exact (hi.trans Nat.lt_two_pow_self)]
    · intro j hj; omega
    · intro j _ hj
      have z := hs j hj
      exact ⟨z.objective,z.weight,z.matched,z.lp,z.rp,z.valid,z.fitW,z.fitL,z.fitR⟩
  obtain ⟨t,ht,v⟩ := Double.scan pre room hb hi (Nat.zero_add (n+r))
  rw [show 46*(n+r)+4 = 3+(46*(n+r)+1) by omega]
  exact ⟨t,Exec.seq (block_exec _ _) ht,v⟩

theorem execution (e : F → Fin q) (hr : 0 < r) (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d)
    (cap : Capacity a b d) :
    ∃ t, Exec (code d) (Contract.initial (b := b) (inputWords e a)) (clocks r n d-1) t ∧
      (∀ j < n+r, Double.Output t (layout r n) (top r n d).log2 j (datum a d j)) ∧
      (∀ z : Word b, z.val < scratch r n →
        t.mem z = (Contract.initial (inputWords e a)).mem z) ∧
      ∀ j < n+r, (t.mem (word b (scratch r n+j))).val = encodeInt (datum a d j).x := by
  obtain ⟨s,hboot,inv⟩ := Prepare.full_run e a d cap.prepare
  have ht : 2 * top r n d + 1 < 2^b := cap.endFit
  have hp := position inv cap.prepare cap.endFit
  have hi : (top r n d).log2 < b := by
    apply (Nat.log2_lt (by unfold top goalBound; positivity : top r n d ≠ 0)).mpr
    omega
  obtain ⟨u,he,hu,hm⟩ := locate_exact hp cap.prepare.bits (by omega)
  rw [Nat.zero_add] at hu
  have huv : u.mem = s.mem := hm
  have hi' (j : ℕ) (hj : j < n+r) :
      Double.Input u (layout r n) (top r n d).log2 j (datum a d j) := by
    have h := first_input inv cap hr hw hj
    refine ⟨?_,?_,?_,?_,?_,h.valid,h.fitW,h.fitL,h.fitR⟩
    all_goals rw [huv]
    · exact h.objective
    · exact h.weight
    · exact h.matched
    · exact h.lp
    · exact h.rp
  obtain ⟨t,hpass,out⟩ := active hu cap.room cap.prepare.bits hi a d hi'
  have before (z : Word b) (hz : z.val < scratch r n + (n+r)) : t.mem z = s.mem z := by
    refine (out.frame z (Or.inl hz) (Or.inl ?_) (Or.inl ?_)).trans (congrFun huv z)
    all_goals simp only [layout]; omega
  have clocksEq : clocks r n d-1 =
      (d+22+15*n+8*r)+(9+((4*(top r n d).log2+1)+(46*(n+r)+4))) := by unfold clocks; omega
  rw [clocksEq]
  refine ⟨t,Exec.seq hboot (Exec.seq (block_exec pointers s) (Exec.seq he hpass)),out.done,?_,?_⟩
  · intro z hz
    exact (before z (by omega)).trans (inv.frame z (Or.inl hz))
  · intro j hj
    have hs := cap.prepare.space
    rw [before _ (by rw [word_exact (by omega)]; omega)]
    exact (first_input inv cap hr hw hj).objective

/-- No hypotheses on machine registers or memory. The output consists
of the complete ordinary endpoint tape, initialized weights/current
prefixes and flags, not a common-basis answer. The clock includes halt. -/
theorem cold (e : F → Fin q) (a : Problem F r n) (d : ℕ)
    (hr : 0 < r) (hn : r ≤ n) (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) :
    let p := compile (code d)
    let b := wordBits (factor p q d (d+6)) n
    let data := inputWords e a
    let P := layout r n
    let i := (top r n d).log2
    legalCode b p ∧ data.length < 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
    clocks r n d ≤ (17*d+200)*n ∧
    ∃ t : State b, run p (clocks r n d) (word b 0) (Contract.initial data) = some t ∧
      (∀ z : Word b, z.val < scratch r n → t.mem z = (Contract.initial data).mem z) ∧
      Adjust.Tape t P.key (Double.endpoints (datum a d) 0 (n+r)) ∧
      (∀ j < n+r, Double.Output t P i j (datum a d j)) ∧
      ∀ j : Fin n ⊕ Fin r,
        (t.mem (word b (P.obj + Prepare.idx j))).val = encodeInt (Prepare.padded a d j) ∧
        Signed.dec (t.mem (word b (P.wt + Prepare.idx j))) = Trace.goal a d i j := by
  intro p b data P i
  obtain ⟨legal,len,space,value,_⟩ := uniform e a p d (d+6) hn hw
  have cap := capacity hr hn hw space value
  obtain ⟨t,he,out,frame,tape⟩ := execution e hr hw cap
  have hspan : (code d).span < 2^b := by
    have hl := legal.1
    unfold p at hl
    rw [compile_length] at hl
    exact Nat.lt_of_succ_lt hl
  have hdata : data.length < 2^b := by
    unfold data
    rw [len]
    exact (Nat.le_add_right _ _).trans_lt space
  refine ⟨legal,hdata,value,clocks_bound hr hn d,t,?_,frame,Double.tape out (Nat.zero_add _),
    out,?_⟩
  · have hc := he.run_compile hspan
    rw [Nat.sub_add_cancel (by unfold clocks; omega)] at hc
    exact hc
  · intro j
    have hj : Prepare.idx j < n+r := by cases j <;> simp only [Prepare.idx] <;> omega
    have ho := out _ hj
    have hw' : Signed.dec (t.mem (word b (P.wt+Prepare.idx j))) =
        signedPrefix (datum a d (Prepare.idx j)).x i := by
      change Signed.dec (t.mem (word b ((layout r n).wt + Prepare.idx j))) = _
      rw [ho.weight, Signed.exact_decode ho.fitW]
    have ht := tape _ hj
    rw [datum_value] at ht hw'
    exact ⟨ht, hw'⟩

end WMI.Cost.First

