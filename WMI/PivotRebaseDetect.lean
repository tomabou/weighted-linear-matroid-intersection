import WMI.PivotRebaseCold

/-!
# Detecting first entry with no scratch-memory sentinel

The input length of the digital schedule is determined by the penalty
on the first ordinary dummy. Re-read its unchanged encoded objective,
then compare the resulting top digit with the actual parked counter.
Arbitrary old scratch is permitted, including in the warm-bank region.
-/
namespace WMI.PivotCache.Rebase.Detect
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.Cold
variable {F : Type} [Field F] {b q r n g h d i k y : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n}

structure Head (s : State b) (r n d : ℕ) : Prop where
  rows : s.mem (word b 0)=word b r
  cols : Header s n
  dummy : (s.mem (word b (scratch r n+n))).val = Prepare.penaltyWord r ((n+2)^d)

theorem Head.keep (H : Head s r n d)
    (fr : ∀ z : Word b, z.val < Slots.base r n+10*r → t.mem z=s.mem z)
    (hr : 0<r) (fit : Slots.base r n+10*r < 2^b) : Head t r n d := by
  have : 1 < scratch r n := by unfold scratch right left;omega
  unfold Slots.base at fr fit
  constructor
  · rw [fr _ (by rw [word_exact (by omega)];omega),H.rows]
  · unfold Header
    rw [fr _ (by rw [word_exact (by omega)];omega)];exact H.cols
  · rw [fr _ (by rw [word_exact (by omega)];omega),H.dummy]

omit [Field F] in
theorem of_raw (R : Boot.Raw s e a d) (hr : 0<r) (fit : scratch r n < 2^b) :
    Head s r n d := by
  have : 0 < scratch r n := by unfold scratch right left;omega
  refine ⟨?_,Bank.header R fit,?_⟩
  · rw [R.frame _ (by rw [word_exact (by omega)];exact this)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(Cold.header e a).1]
    rfl
  · rw [R.obj n (by omega),← First.datum_target,Prepare.target,dite_eq_right (by omega)]

theorem reset {m : Match a d (i+1)} (R : Link.Fresh s t m)
    (hr : 0<r) (f : s.mem (word b 0) = word b r) (h : Header s n)
    (fit : scratch r n < 2^b) : Head t r n d := by
  have : 1 < scratch r n := by unfold scratch right left;omega
  have keep (z : Word b) (hz : z.val < scratch r n) : t.mem z=s.mem z :=
    R.raw.frame z (Or.inl (hz.trans_le (Nat.le_add_right _ _)))
  constructor
  · rw [keep _ (by rw [word_exact (by omega)];omega),f]
  · unfold Header
    rw [keep _ (by rw [word_exact (by omega)];omega)];exact h
  · let j : Fin n ⊕ Fin r := .inr ⟨0,hr⟩
    have h₀ : Prepare.idx j=n := rfl
    have hx := (R.weights j).1
    rw [← Prepare.target_exact,h₀,Prepare.target,dite_eq_right (by omega)] at hx
    exact hx

private theorem halve {x : ℕ} (h : x < 2^b) (hb : 1 < b) :
    Bin.eval .shr (word b x) (word b 1) = word b (x/2) := by
  have h1 := hb.trans Nat.lt_two_pow_self
  rw [Bin.eval,word_exact h,word_exact h1,ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one]

theorem start (H : Head s r n d) (hb : 1<b) :
    Counter.Scanning (execute Counter.clear s) (First.top r n d) 0 := by
  have h₀ := H.rows
  have h₁ : s.mem (word b 1) = word b n := H.cols
  have hp : (execute Counter.clear s).reg 207 = word b (scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))) (Bin.eval .mul (s.mem (word b 0))
      (s.mem (word b 1))) = _
    rw [h₀,h₁,wAdd,wMul,wAdd,wAdd]; rfl
  have ht := (s.mem (word b (scratch r n+n))).isLt
  rw [H.dummy] at ht
  have hw : s.mem (word b (scratch r n+n)) = word b (Prepare.penaltyWord r ((n+2)^d)) := by
    apply Fin.ext
    rw [H.dummy,word_exact ht]
  refine ⟨rfl,rfl,?_⟩
  change Bin.eval .shr (Bin.eval .shr (s.mem (Bin.eval .add ((execute Counter.clear s).reg 207)
      (s.mem (word b 1)))) (word b 1)) (word b 1) = _
  rw [hp,h₁,wAdd,hw,halve ht hb,halve (by omega) hb]
  have he : Prepare.penaltyWord r ((n+2)^d)/2 = First.top r n d := by
    unfold Prepare.penaltyWord First.top; omega
  rw [he]

def read : List Op := [.load 189 90,.alu .eq 188 190 189]
def code (j : ℕ) := Cmd.seq Counter.count (.seq (block (Bank.position j)) (block read))
def steps (r n d j : ℕ) := 4*(First.top r n d).log2+15+(j+6+2)

theorem check {j : ℕ} (H : Head s r n d) (hb : 1<b)
    (held : Spill.Parked s j n (word b i)) (hi : i≤(First.top r n d).log2) :
    ∃ t, Exec (code j) s (steps r n d j) t ∧ t.mem=s.mem ∧
      t.reg 188=word b (if (First.top r n d).log2=i then 1 else 0) := by
  have ht := (s.mem (word b (scratch r n+n))).isLt
  rw [H.dummy] at ht
  have htop : 2*First.top r n d+1<2^b := ht
  have bounds : (First.top r n d).log2<2^b := (Nat.log2_le_self _).trans_lt (by omega)
  obtain ⟨u,he,hv,hm⟩ := Counter.scan (start H hb) hb (by omega)
  have count : Exec Counter.count s (4*(First.top r n d).log2+15) u := by
    rw [show 4*(First.top r n d).log2+15=14+(4*(First.top r n d).log2+1) by omega]
    exact .seq (block_exec _ _) he
  have hu : u.mem=s.mem := hm
  have hd : Header u n := (congrFun hu _).trans H.cols
  let v := execute (Bank.position j) u
  obtain ⟨loc,mem,keep⟩ := Bank.position_exec j hd
  have hc : v.reg 190=word b (First.top r n d).log2 := by
    rw [show v.reg 190=u.reg 190 from keep _ (by decide) (by decide) (by decide) (by decide),
      hv,Nat.zero_add]
  have addr : v.mem (v.reg 90)=word b i := by
    rw [show v.reg 90 = _ from loc.2,show v.mem = _ from mem,hu]
    exact held
  refine ⟨execute read v,?_,mem.trans hu,?_⟩
  · unfold steps
    have pay : (Bank.position j).length+read.length = j+6+2 := by rw [Spill.position_length];rfl
    have proc := Exec.seq (block_exec (Bank.position j) u) (block_exec read v)
    rw [pay] at proc
    exact Exec.seq count proc
  · change Bin.eval .eq (v.reg 190) (v.mem (v.reg 90)) = _
    rw [hc,addr,Bin.eval,word_exact bounds,word_exact (hi.trans_lt bounds)]

end WMI.PivotCache.Rebase.Detect
