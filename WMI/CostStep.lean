import WMI.CostChain
import WMI.Signed

/-!
# Pair-level flat RAM step using the prepared tape

A nine-instruction extraction converts a signed-magnitude tape bit into
a two's-complement digit. The existing eight-instruction Double follows
immediately on its output, preserving the tape. The index is zero-based,
least significant first; the controller visits indices in reverse order.
-/
namespace WMI.Cost.Step
open WMI.RAM WMI.Contract

def extract : List Op :=
  [.lit 216 1, .load 211 209, .alu .band 212 211 216, .alu .shr 213 211 216,
   .alu .shr 213 213 210, .alu .band 213 213 216, .alu .mul 214 213 212,
   .alu .add 214 214 214, .alu .sub 224 213 214]

def pairCode := Cmd.seq (block extract) (block Signed.double)

variable {b i : ℕ} {s : State b} {x : ℤ}

theorem extract_exact (hb : 1 < b) (hi : i < b)
    (index : (s.reg 210).val = i) (cell : (s.mem (s.reg 209)).val = encodeInt x) :
    (execute extract s).reg 224 = Signed.enc b (Reference.signedBit x i) := by
  let one := word b 1
  let w := s.mem (s.reg 209)
  let a := Bin.eval .band w one
  let m := Bin.eval .shr w one
  let u := Bin.eval .shr m (s.reg 210)
  let z := Bin.eval .band u one
  have hp : 1 < 2^b := hb.trans Nat.lt_two_pow_self
  have hn : a = Signed.enc b (if x < 0 then 1 else 0) := by
    unfold a one w
    rw [Bin.eval, cell, word_exact hp, Nat.and_one_is_mod]
    split <;> rename_i hsign <;> simp [encodeInt, hsign, Signed.enc_one, Signed.enc_zero]
  have hm : m.val = x.natAbs := by
    unfold m w one
    rw [Digit.shifted (by rwa [word_exact hp]), cell, word_exact hp]
    unfold encodeInt
    split <;> omega
  have hu : u.val = x.natAbs / 2^i := by
    unfold u
    rw [Digit.shifted (by rwa [index]), hm, index]
  have hz : z = Signed.enc b ((x.natAbs / 2^i % 2 : ℕ):ℤ) := by
    unfold z one
    rw [Bin.eval, hu, word_exact hp, Nat.and_one_is_mod, Signed.enc_nat]
  change Bin.eval .sub z (Bin.eval .add (Bin.eval .mul z a) (Bin.eval .mul z a)) = _
  rw [hn,hz,Signed.mul,Signed.add,Signed.sub]
  congr 1
  have hh := Nat.mod_lt (x.natAbs / 2^i) (by decide : 0 < 2)
  by_cases hs : x < 0 <;> by_cases hd : x.natAbs / 2^i % 2 = 1 <;>
    simp only [Reference.signedBit, Nat.testBit_eq_decide_div_mod_eq, hs, hd,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, mul_one, mul_zero] <;> omega

theorem pair_step {l r : GX.Key} {m : Bool}
    (h : Signed.Pair s l r (signedPrefix x (i+1)) m)
    (hok : GX.PairOK m (signedPrefix x (i+1)) l r)
    (hb : 1 < b) (hi : i < b) (index : (s.reg 210).val = i)
    (cell : (s.mem (s.reg 209)).val = encodeInt x)
    (fw : Signed.Fits b (signedPrefix x i))
    (fl : Signed.Fits b (2*l.p+1)) (fr : Signed.Fits b (2*r.p-1)) :
    let l' : GX.Key := ⟨2*l.p+1, 1, false⟩
    let r' : GX.Key := ⟨2*r.p-1, 0, false⟩
    ∃ t, Exec pairCode s 17 t ∧ t.mem = s.mem ∧
      Signed.Pair t l' r' (signedPrefix x i) false ∧ GX.PairOK false (signedPrefix x i) l' r' ∧
      Signed.dec (t.reg 220) = signedPrefix x i ∧
      Signed.dec (t.reg 221) = l'.p ∧ Signed.dec (t.reg 222) = r'.p := by
  intro l' r'
  let u := execute extract s
  have h' : Signed.Pair u l r (signedPrefix x (i+1)) m := ⟨h.wt,h.lp,h.rp,h.matched⟩
  have hw : Signed.Fits b (2*signedPrefix x (i+1) + Reference.signedBit x i) := by
    rwa [signed_step]
  obtain ⟨he,hm,hpair,hpost,hv⟩ := Signed.double_exact h' (extract_exact hb hi index cell)
    hok (signedBit_range _ _) hw fl fr
  rw [signed_step] at hpair hpost hv
  exact ⟨_,Exec.seq (block_exec extract s) he,hm,hpair,hpost,hv⟩

theorem signedPrefix_magnitude (x : ℤ) (i : ℕ) : (signedPrefix x i).natAbs ≤ x.natAbs := by
  unfold signedPrefix withSign
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact Nat.div_le_self _ _

variable {F : Type} [Field F] {r n d q : ℕ} {a : Problem F r n}

theorem prepared_pair (p : Program) (ha : a.admissible d)
    (j : Fin n ⊕ Fin r) (hi : i < Trace.lengthBits r n d)
    {s : State (wordBits (Cold.factor p q d (d+6)) n)} {l v : GX.Key} {m : Bool}
    (h : Signed.Pair s l v (Trace.goal a d (i+1) j) m)
    (hok : GX.PairOK m (Trace.goal a d (i+1) j) l v)
    (index : (s.reg 210).val = i)
    (cell : (s.mem (s.reg 209)).val = encodeInt (Prepare.padded a d j))
    (hl : l.p.natAbs ≤ (n+2)^(d+6)) (hv : v.p.natAbs ≤ (n+2)^(d+6)) :
    let l' : GX.Key := ⟨2*l.p+1, 1, false⟩
    let v' : GX.Key := ⟨2*v.p-1, 0, false⟩
    ∃ t, Exec pairCode s 17 t ∧ t.mem = s.mem ∧
      Signed.Pair t l' v' (Trace.goal a d i j) false ∧ GX.PairOK false (Trace.goal a d i j) l' v' ∧
      Signed.dec (t.reg 220) = Trace.goal a d i j ∧
      Signed.dec (t.reg 221) = l'.p ∧ Signed.dec (t.reg 222) = v'.p := by
  let width := wordBits (Cold.factor p q d (d+6)) n
  have hb : (d+3)*logUnit n ≤ width :=
    Nat.mul_le_mul_right (logUnit n) (by unfold Cold.factor; omega)
  have hroom : 1 < width := by unfold logUnit at hb; rw [Nat.mul_add,Nat.mul_one] at hb; omega
  have hi' := hi.trans_le ((Trace.lengthBits_le ha.2.1).trans hb)
  have hw := (signedPrefix_magnitude (Prepare.padded a d j) i).trans
    ((Prepare.padded_bound ha.2.2.1 ha.1 j).trans (goal_poly ha.2.1 (le_refl _)))
  have hg := hw.trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (by omega : d+3 ≤ d+6))
  apply pair_step h hok hroom hi' index cell
  · apply Signed.fits_scratch
    omega
  · apply Signed.fits_scratch
    have hx := Int.natAbs_add_le (2*l.p) 1
    rw [Int.natAbs_mul] at hx
    norm_num at hx
    omega
  · apply Signed.fits_scratch
    have hx := Int.natAbs_sub_le (2*v.p) 1
    rw [Int.natAbs_mul] at hx
    norm_num at hx
    omega

end WMI.Cost.Step

