import WMI.PackedWalk
import WMI.TensorGrowth

/-!
# Runtime minimal-power padding
A fixed program reads the maximum requested dimension. It finds the first
base power at least that size, its exponent, and pays each scalar comparison.
This prelude replaces the mathematical witness of padding depth by an actual
Word-RAM computation. The computed depth uses the tensor kernel ABI r61.
-/
namespace WMI.Packed.PadRAM
open WMI.RAM WMI.Packed.Walk
variable {b a u d : ℕ} {s : State b}

def setup (a : ℕ) : List Op :=
  [.lit 61 0,.lit 121 1,.lit 123 1,.lit 133 a,.alu .lt 122 121 120]

def more : List Op :=
  [.alu .mul 121 121 133,.alu .add 61 61 123,.alu .lt 122 121 120]

def code (a : ℕ) : Cmd := .seq (block (setup a)) (.loop 122 (block more))

/-- Inputs and heap anchors are untouched by the padding prelude. -/
theorem saves (a : ℕ) (z : Reg)
    (h : z ≠ 61 ∧ z ≠ 121 ∧ z ≠ 122 ∧ z ≠ 123 ∧ z ≠ 133) :
    Rows.saves z (code a) = true := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  simp [code,setup,more,block,Rows.saves,Rows.silent,h0,h1,h2,h3,h4]

structure Ready (s : State b) (a u d : ℕ) : Prop where
  extent : s.reg 120 = word b u
  padded : s.reg 121 = word b (a^d)
  running : s.reg 122 = word b (if a^d < u then 1 else 0)
  one : s.reg 123 = word b 1
  radix : s.reg 133 = word b a
  depth : s.reg 61 = word b d

private theorem wLt {x y : ℕ} (hx : x < 2^b) (hy : y < 2^b) :
    Bin.eval .lt (word b x) (word b y) = word b (if x<y then 1 else 0) := by
  rw [Bin.eval,word_exact hx,word_exact hy]

private theorem loop_exec {d rem : ℕ} (ha : 2 ≤ a) (hu : u ≤ a^(d+rem))
    (hm : ∀ k < d+rem, a^k < u) (h : Ready s a u d)
    (fit : a^(d+rem) < 2^b) :
    ∃ t, Exec (.loop 122 (block more)) s (1+5*rem) t ∧
      Ready t a u (d+rem) ∧ t.mem = s.mem := by
  induction rem generalizing d s with
  | zero =>
    have h0 : s.reg 122 = word b 0 := by
      have hu' : u ≤ a^d := hu
      rw [h.running,ite_eq_right (Nat.not_lt_of_ge hu')]
    exact ⟨s,.stop h0,h,rfl⟩
  | succ n ih =>
    have hend : d+(n+1)=d+1+n := by omega
    have hpow : a^(d+1) < 2^b := (Nat.pow_le_pow_right (by omega) (by omega)).trans_lt fit
    have hnz : s.reg 122 ≠ word b 0 := by
      rw [h.running,ite_eq_left (hm d (by omega))]
      exact wNonzero (Nat.lt_of_le_of_lt (Nat.one_le_pow _ _ (by omega)) fit) (by decide)
    let v := execute more s
    have hp : v.reg 121 = word b (a^(d+1)) := by
      change Bin.eval .mul (s.reg 121) (s.reg 133) = _
      rw [h.padded,h.radix,wMul,Nat.pow_succ]
    have hd : v.reg 61 = word b (d+1) := by
      change Bin.eval .add (s.reg 61) (s.reg 123) = _
      rw [h.depth,h.one,wAdd]
    have hc : v.reg 122 = word b (if a^(d+1) < u then 1 else 0) := by
      change Bin.eval .lt (v.reg 121) (s.reg 120) = _
      rw [hp,h.extent,wLt hpow (hu.trans_lt fit)]
    have H : Ready v a u (d+1) := ⟨h.extent,hp,hc,h.one,h.radix,hd⟩
    obtain ⟨t,ex,ht,hm'⟩ := ih (by rwa [← hend]) (by rwa [← hend]) H (by rwa [← hend])
    have E : Exec (.loop 122 (block more)) s (1+5*(n+1)) t := by
      rw [show 1+5*(n+1)=1+more.length+1+(1+5*n) by simp [more]; omega]
      exact .more hnz (block_exec _ _) ex
    exact ⟨t,E,hend ▸ ht,hm'⟩

/-- Under the usual polynomial word bound, the first power and depth
are obtained with 6+5·depth machine steps and no memory accesses. -/
theorem depth_exec (ha : 2 ≤ a) (hu : 0 < u) (h : s.reg 120 = word b u)
    (fit : a*u ≤ 2^b) :
    ∃ d t, Exec (code a) s (6+5*d) t ∧ Ready t a u d ∧
      u ≤ a^d ∧ a^d < a*u ∧ (∀ k < d, a^k < u) ∧ t.mem = s.mem := by
  have hex : ∃ d : ℕ, u ≤ a^d :=
    ⟨u,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ha _)⟩
  let d := Nat.find hex
  have hd : u ≤ a^d := Nat.find_spec hex
  have hm : ∀ k < d, a^k < u := fun k hk => Nat.lt_of_not_ge (Nat.find_min hex hk)
  have hlt : a^d < a*u := by
    by_cases he : d = 0
    · rw [he,Nat.pow_zero]
      exact lt_of_lt_of_le (show 1 < 2*1 by decide) (Nat.mul_le_mul ha hu)
    · obtain ⟨d',hd'⟩ := Nat.exists_eq_succ_of_ne_zero he
      rw [hd',Nat.pow_succ]
      rw [Nat.mul_comm a u]
      exact Nat.mul_lt_mul_of_pos_right (hm d' (by omega)) (show 0<a by omega)
  let v := execute (setup a) s
  have h1 : 1 < 2^b := (Nat.one_le_pow _ _ (by omega)).trans_lt (hlt.trans_le fit)
  have hu' : u < 2^b := hd.trans_lt (hlt.trans_le fit)
  have hcmp : v.reg 122 = word b (if 1<u then 1 else 0) := by
    change Bin.eval .lt (word b 1) (s.reg 120) = _
    rw [h,wLt h1 hu']
  have H : Ready v a u 0 := ⟨h,rfl,hcmp,rfl,rfl,rfl⟩
  obtain ⟨t,ht,hT,hmem⟩ := loop_exec (rem:=d) ha (by simpa using hd)
    (by simpa using hm) H (by simpa using hlt.trans_le fit)
  have ht' : Exec (code a) s (6+5*d) t := by
    rw [show 6+5*d = (setup a).length+(1+5*d) by simp [setup]; omega]
    exact .seq (block_exec _ _) ht
  exact ⟨d,t,ht',by simpa using hT,hd,hlt,hm,hmem⟩

end WMI.Packed.PadRAM

