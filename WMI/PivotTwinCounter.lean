import WMI.PivotTwinBoundary
import WMI.CostOuter

/-!
# Saving the scale counter during the numerical trace

Counter 190 is private to the outer digit loop, but is general scratch
within the numerical engine. Reserve a single word strictly between the
two-bank lease and the online provider. Store once, before setting up the
support image, and restore once, just before leaving a scale. There is
no per-epoch entry or exit cost. Both addresses are recomputed from the
raw header; no register in the body of a scale is reserved for the pointer.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX
variable {F : Type} [Field F] {b q r n g h a j d i k : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B : Book F r n} {P : Engines e η g h}
  {D : Problem F r n} {ha : D.admissible d}

def Engines.reserve (P : Engines e η g h) := Bank.next q h (P.lease true)

def Engines.cell (P : Engines e η g h) (n : ℕ) := ptr P.reserve n

theorem Engines.region (P : Engines e η g h) (a : ℕ) (H : Space q r n g h) :
    P.stop r n ≤ P.cell n ∧ P.cell n + 1 + (n+2)^a ≤ ptr (P.tier a) n := by
  refine ⟨Bank.apart H.pos H.rank H.right q _,?_⟩
  have high : P.cell n ≤ (n+2)^(P.reserve+a) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have mid : (n+2)^a ≤ (n+2)^(P.reserve+a) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  have pos : 0 < (n+2)^a := by positivity
  have hr := H.pos
  have hn := H.rank
  have triple := Nat.mul_le_mul_left ((n+2)^(P.reserve+a)) (show 3 ≤ n+2 by omega)
  change _ ≤ (n+2)^(P.reserve+a+1)
  rw [pow_succ];omega

namespace Spill

def save (j : ℕ) := Cmd.seq (block (Bank.position j)) (.op (.store 90 190))
def restore (j : ℕ) := Cmd.seq (block (Bank.position j)) (.op (.load 190 90))
def wrap (j : ℕ) (z : Cmd) := Cmd.seq (save j) (.seq z (restore j))

def Parked (s : State b) (j n : ℕ) (counter : Word b) :=
  s.mem (word b (ptr j n)) = counter

def Frame (s t : State b) :=
  ∀ x : Reg, x ≠ 89 → x ≠ 90 → x ≠ 185 → x ≠ 203 → x ≠ 190 → t.reg x = s.reg x

theorem position_length (j : ℕ) : (Bank.position j).length = j+6 := by
  simp only [Bank.position,List.length_append,AspectGate.power_length,show Bank.move.length=4
    from rfl,List.length_cons,List.length_nil]
  omega

theorem park (j : ℕ) (hd : Header s n) (fit : ptr j n < 2^b) :
    ∃ t, Exec (save j) s (j+7) t ∧ Parked t j n (s.reg 190) ∧
      (∀ a : Word b, a.val ≠ ptr j n → t.mem a=s.mem a) ∧
      Frame s t ∧ t.reg 190 = s.reg 190 := by
  let v := execute (Bank.position j) s
  obtain ⟨addr,mem,regs⟩ := position_exec j hd
  have same : v.reg 190 = s.reg 190 := regs 190 (by decide) (by decide) (by decide) (by decide)
  have exactAddr : v.reg 90 = word b (ptr j n) := addr.2
  refine ⟨v.write (v.reg 90) (v.reg 190),?_,?_,?_,fun x a b c d _ => regs x a b c d,same⟩
  · rw [show j+7=(Bank.position j).length + 1 by rw [position_length]]
    exact .seq (block_exec _ _) .op
  · unfold Parked
    rw [exactAddr,State.write_eq,same]
  · intro a h
    have ne : a ≠ v.reg 90 := by
      intro X
      apply h
      rw [X,exactAddr,word_exact fit]
    rw [State.write_ne _ _ ne];exact congrFun mem a

theorem load (hd : Header t n) {w : Word b} (parked : Parked t j n w) :
    ∃ u, Exec (restore j) t (j+7) u ∧ u.reg 190 = w ∧ u.mem = t.mem ∧ Frame t u := by
  let v := execute (Bank.position j) t
  obtain ⟨addr,mem,regs⟩ := position_exec j hd
  refine ⟨v.put 190 (v.mem (v.reg 90)),?_,?_,mem,?_⟩
  · rw [show j+7=(Bank.position j).length + 1 by rw [position_length]]
    exact .seq (block_exec _ _) .op
  · rw [State.put_eq,show v.reg 90 = _ from addr.2,show v.mem = _ from mem];exact parked
  · intro x a b c d hx
    rw [State.put_ne _ _ hx]; exact regs x a b c d

theorem start (S : Staged P ha s hb a) :
    ∃ t, Exec (save P.reserve) s (P.reserve+7) t ∧ Staged P ha t hb a ∧
      Parked t P.reserve n (s.reg 190) ∧
      (∀ z : Word b, z.val ≠ P.cell n → t.mem z = s.mem z) ∧
      t.reg 190 = s.reg 190 := by
  obtain ⟨gap,room⟩ := P.region a S.cache.space
  have cap : ptr (P.tier a) n ≤ ptr (P.tier a+1) n :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have high := cap.trans_lt S.high
  have fit : P.cell n < 2^b := by omega
  obtain ⟨t,go,parked,x,frame,same⟩ := park P.reserve (n:=n) S.cache.cols fit
  refine ⟨t,go,S.keep (fun z hz => x z (ne_of_lt (hz.trans_le gap))) ?_,parked,x,same⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  apply frame <;> intro eq <;> subst z <;> norm_num at hz

theorem Parked.keep {w : Word b} (held : Parked s P.reserve n w) (H : Space q r n g h)
    (lower : P.cell n < i) (fits : i ≤ 2^b)
    (fr : ∀ z : Word b, P.stop r n ≤ z.val → z.val < i → t.mem z=s.mem z) :
    Parked t P.reserve n w := by
  have h := word_exact (lower.trans_le fits)
  have l := (P.region 0 H).1
  change t.mem (word b (P.cell n)) = _
  rw [fr _ (by rw [h];exact l) (by rw [h];exact lower)]
  exact held

theorem finish {z : Cmd}
    (entry : Exec (save j) s (j+7) v) (body : Exec z v k t)
    (hd : Header t n) (held : Parked t j n (s.reg 190))
    (text : (wrap j z).span < 2^b) :
    ∃ u, Exec (wrap j z) s (k+2*j+14) u ∧
      RAM.run (compile (wrap j z)) (k+2*j+15) (word b 0) s = some u ∧
      u.reg 190=s.reg 190 ∧ u.mem=t.mem ∧ Frame t u := by
  obtain ⟨u,ticks,counter,mem,frame⟩ := load hd held
  have run : Exec (wrap j z) s (k+2*j+14) u := by
    rw [show k+2*j+14=j+7+(k+(j+7)) by omega]
    exact .seq entry (.seq body ticks)
  exact ⟨u,run,run.run_compile text,counter,mem,frame⟩


open WMI.Cost.Trace

/-- Counter destruction in the body is allowed: its only postcondition
about registers is discharged by the measured reload from the saved word. -/
theorem posted {m : Match D d i}
    (exit : Outer.Posted (t.put 190 (word b i)) i m)
    (same : v.mem=t.mem) (counter : v.reg 190 = word b i) :
    Outer.Posted v i m := by
  cases i with
  | zero =>
    change Decode.Input _ _ at exit ⊢
    obtain ⟨x,y,a,z⟩ := exit
    simp only [State.put_mem,Transfer.pl] at x y z
    refine ⟨?_,?_,a,?_⟩
    · rw [same];exact x
    · rw [same];exact y
    · simp only [Transfer.pl,same];exact z
  | succ i =>
    change Link.Resident _ _ at exit ⊢
    let w := execute WMI.Cost.Counter.tick (t.put 190 (word b (i+1)))
    let u := execute WMI.Cost.Counter.tick v
    have mem : u.mem=w.mem := same
    have digit : u.reg 210=w.reg 210 := by
      change Bin.eval .sub (v.reg 190) (word b 1) = Bin.eval .sub (word b (i+1)) (word b 1)
      rw [counter]
    change Link.Resident u _
    change Link.Resident w _ at exit
    obtain ⟨x,y,c,l,o,z,a,f,b,g,h,m,n,t,s,e⟩ := exit
    refine ⟨?_,?_,?_,l,o,z,?_,?_,?_,?_,?_,?_,?_,t,s,e⟩
    · rw [mem];exact x
    · rw [mem];exact y
    · rw [digit];exact c
    · intro j;rw [mem];exact a j
    · intro j;rw [mem];exact f j
    · intro j;rw [mem];exact b j
    · intro j;rw [mem];exact g j
    · intro j;rw [mem];exact h j
    · intro j;rw [Transfer.pl,mem];exact m j
    · intro j;rw [Transfer.pr,mem];exact n j

/-- Put the wrapper around the *same* scale command, preserving its
whole physical output and offering the ABI used by Outer.Kernel. -/
theorem executeScale {z : Cmd} {m : Match D d (i+1)} (R : Round m)
    (entry : Exec (save j) s (j+7) v) (body : Exec z v k t)
    (ctr : (s.reg 190).val=i) (hd : Header t n) (held : Parked t j n (s.reg 190))
    (exit : Outer.Posted (t.put 190 (word b i)) i R.finish)
    (text : (wrap j z).span < 2^b) :
    ∃ u, Exec (wrap j z) s (k+2*j+14) u ∧
      RAM.run (compile (wrap j z)) (k+2*j+15) (word b 0) s = some u ∧
      (u.reg 190).val=i ∧ Outer.Posted u i R.finish ∧ u.mem=t.mem ∧ Frame t u := by
  obtain ⟨u,he,run,counter,mem,frame⟩ := finish entry body hd held text
  have hdigit : s.reg 190 = word b i := by rw [←ctr,word_round]
  exact ⟨u,he,run,by rw [counter,ctr],posted exit mem (counter.trans hdigit),mem,frame⟩

/-- The constant in a scale envelope absorbs both memory instructions
and both pointer chains (also one halt, if requested independently). -/
theorem charged {m : Match D d (i+1)} (R : Round m) (shape : 0 < n)
    {σ τ : ℝ} (pos : 0 ≤ σ) (body : (k:ℝ) ≤ τ*ledger R.buffers σ) (j : ℕ) :
    ((k+2*j+15:ℕ):ℝ) ≤ (τ+2*j+15)*ledger R.buffers σ := by
  have credit {N : ℕ} (hn : 0 < N) {S : Cost.Scale r N} {Y : Paths r} (X : Buffers S Y) :
      1 ≤ ledger X σ := by
    have hm : 0 ≤ S.mass := by
      unfold Cost.Scale.mass Epochs.mass
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    have lo : 1 ≤ (X.fullEvents:ℝ) := by
      exact_mod_cast show 1 ≤ X.fullEvents by unfold Buffers.fullEvents;omega
    have high : 1 ≤ (N:ℝ) := by exact_mod_cast hn
    refine (one_le_mul_of_one_le_of_one_le lo (high.trans (le_add_of_nonneg_right
      (by positivity : 0 ≤ (N:ℝ)*r*σ)))).trans ?_
    unfold ledger workEvents
    exact le_add_of_nonneg_right (by positivity)
  have base := credit (by omega) R.buffers
  have unit := mul_le_mul_of_nonneg_left base (by positivity : (0:ℝ) ≤ 2*j+15)
  push_cast
  linarith only [unit,body]

end Spill
end WMI.PivotCache.Twin
