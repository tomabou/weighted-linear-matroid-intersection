import WMI.PackedLoad
import Mathlib.Tactic.Ring

/-!
# Whole-matrix cold packing

Read a contiguous row-major matrix of scalar symbols and produce
q words per chunk, with the final chunk of each row handled separately.
Registers 11 and 12 hold the source and destination cursors, 13 the
number of columns per row, 14 the alphabet size, 15 the remaining rows,
16 the constant one, 17 the lane count, and 19 the remaining columns.
-/
namespace WMI.Packed.Rows

open WMI.RAM WMI.Packed.Load
variable {b src dst cols rows L q n : ℕ} {s t : State b}

def silent (z : Reg) : Op → Bool
  | .lit d _ | .mov d _ | .alu _ d _ _ | .load d _ => z != d
  | .store _ _ => true

def saves (z : Reg) : Cmd → Bool
  | .skip => true
  | .op op => silent z op
  | .seq a c | .branch _ a c => saves z a && saves z c
  | .loop _ a => saves z a

theorem saved {c : Cmd} {k : ℕ} (he : Exec c s k t) (z : Reg) (hs : saves z c = true) :
    t.reg z = s.reg z := by
  induction he with
  | skip | stop => rfl
  | @op s op =>
    cases op <;> simp [saves, silent, Op.exec] at hs ⊢ <;> exact State.put_ne _ _ hs
  | seq _ _ ih ik | more _ _ _ ih ik =>
    simp [saves] at hs
    first
    | exact (ik hs.2).trans (ih hs.1)
    | exact (ik hs).trans (ih hs)
  | yes _ _ ih => exact ih (Bool.and_eq_true _ _ |>.mp hs).1
  | no _ _ ih => exact ih (Bool.and_eq_true _ _ |>.mp hs).2

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem sub {x y : ℕ} (h : x < 2^b) (hle : y ≤ x) :
    Bin.eval .sub (word b x) (word b y) = word b (x-y) := by
  rw [Bin.eval, word_exact h, word_exact (show y < 2^b by omega)]
  apply Fin.ext
  rw [word_val, word_val, show x + 2^b - y = x-y+2^b by omega, Nat.add_mod_right]

private theorem nonzero {x : ℕ} (h : x < 2^b) (hx : 0 < x) : word b x ≠ word b 0 := by
  intro he
  have hh := congrArg Fin.val he
  rw [word_exact h, word_exact (show 0 < 2^b by omega)] at hh
  omega

def prep : List Op :=
  [.mov 0 11, .mov 2 12, .mov 3 14, .alu .lt 23 19 17]

def choose : Cmd :=
  .branch 23 (.op (.mov 1 19)) (block [.mov 1 17, .mov 1 1])

def advance : List Op :=
  [.alu .add 11 11 1, .alu .add 12 12 14, .alu .sub 19 19 1]

def chunk : Cmd :=
  .seq (block prep) (.seq choose (.seq packer (block advance)))

def line : Cmd := .loop 19 chunk

def row : Cmd :=
  .seq (.op (.mov 19 13)) (.seq line (.op (.alu .sub 15 15 16)))

def table : Cmd := .loop 15 row

structure Ready (s : State b) (src dst cols rows q L : ℕ) : Prop where
  ptr : s.reg 11 = word b src
  out : s.reg 12 = word b dst
  width : s.reg 13 = word b cols
  alphabet : s.reg 14 = word b q
  count : s.reg 15 = word b rows
  one : s.reg 16 = word b 1
  lanes : s.reg 17 = word b L

private theorem pick (h : Ready s src dst cols rows q L) (hn : s.reg 19 = word b n)
    (hn' : n < 2^b) (hL : L < 2^b) :
    ∃ u, Exec choose (execute prep s) 3 u ∧ u.mem = s.mem ∧
      u.reg 0 = word b src ∧ u.reg 1 = word b (min n L) ∧
      u.reg 2 = word b dst ∧ u.reg 3 = word b q := by
  let v := execute prep s
  have hcmp : v.reg 23 = word b (if n < L then 1 else 0) := by
    change Bin.eval .lt (s.reg 19) (s.reg 17) = _
    rw [hn, h.lanes, Bin.eval, word_exact hn', word_exact hL]
  by_cases he : n < L
  · rw [ite_eq_left he] at hcmp
    have hh : v.reg 23 ≠ word b 0 := hcmp ▸ nonzero (by omega) (by decide)
    rw [min_eq_left he.le]
    exact ⟨v.put 1 (v.reg 19),.yes hh .op,rfl,h.ptr,hn,h.out,h.alphabet⟩
  · rw [ite_eq_right he] at hcmp
    rw [min_eq_right (by omega)]
    exact ⟨_,.no hcmp (block_exec _ _),rfl,h.ptr,h.lanes,h.out,h.alphabet⟩

private theorem one (h : Ready s src dst cols rows q L) (hn : s.reg 19 = word b n)
    (hq : q < 2^b) (hL : L ≤ b) (hsrc : src+n ≤ dst)
    (hd : dst+q ≤ 2^b) (hn' : n < 2^b) :
    ∃ t, Exec chunk s (13+q*(11+9*min n L)) t ∧
      Ready t (src+min n L) (dst+q) cols rows q L ∧
      t.reg 19 = word b (n-min n L) ∧ Outside s t dst q ∧
      ∀ z < q, ∀ i : Fin b, (t.mem (word b (dst+z))).val.testBit i.val = true ↔
        i.val < min n L ∧ s.mem (word b (src+i.val)) = word b z := by
  obtain ⟨u,hc,hm,h₀,h₁,h₂,h₃⟩ := pick h hn hn' (hL.trans_lt Nat.lt_two_pow_self)
  obtain ⟨v,he,hf,hb⟩ := pack_exec ((min_le_right _ _).trans hL) hq
    (Or.inl (by omega)) (by omega) hd h₀ h₁ h₂ h₃
  have hw : Exec (.seq (block prep) (.seq choose packer)) s
      (prep.length + (3 + (3+q*(11+9*min n L)))) v := .seq (block_exec _ _) (.seq hc he)
  have hv : v.reg 1 = word b (min n L) := (saved he 1 (by decide)).trans h₁
  have hmem : (execute advance v).mem = v.mem := rfl
  rw [show 13+q*(11+9*min n L) = prep.length +
      (3 + ((3+q*(11+9*min n L)) + advance.length)) by simp [prep,advance]; omega]
  refine ⟨execute advance v,.seq (block_exec _ _) (.seq hc (.seq he (block_exec _ _))),
    ⟨?_,?_,(saved hw 13 (by decide)).trans h.width,(saved hw 14 (by decide)).trans h.alphabet,
      (saved hw 15 (by decide)).trans h.count,(saved hw 16 (by decide)).trans h.one,
      (saved hw 17 (by decide)).trans h.lanes⟩,?_,?_,?_⟩
  · change Bin.eval .add (v.reg 11) (v.reg 1) = _
    rw [saved hw 11 (by decide), h.ptr, hv, add]
  · change Bin.eval .add (v.reg 12) (v.reg 14) = _
    rw [saved hw 12 (by decide), saved hw 14 (by decide), h.out, h.alphabet, add]
  · change Bin.eval .sub (v.reg 19) (v.reg 1) = _
    rw [saved hw 19 (by decide), hn, hv, sub hn' (min_le_left _ _)]
  · intro a ha
    rw [hmem, hf a ha, hm]
  · intro z hz i
    rw [hmem, hb z hz i, hm]

def parts (n L : ℕ) := (n + L - 1) / L

theorem parts_zero (hl : 0 < L) : parts 0 L = 0 := by
  unfold parts
  exact Nat.div_eq_of_lt (by omega)

theorem parts_step (hn : 0 < n) (hl : 0 < L) :
    parts n L = parts (n-min n L) L + 1 := by
  by_cases h : n ≤ L
  · rw [min_eq_left h, Nat.sub_self, parts_zero hl]
    unfold parts
    rw [show n+L-1 = n-1+L by omega, Nat.add_div_right _ hl, Nat.div_eq_of_lt (by omega)]
  · rw [min_eq_right (by omega)]
    unfold parts
    rw [show n+L-1 = (n-L+L-1)+L by omega, Nat.add_div_right _ hl]

theorem parts_le (hl : 0 < L) : parts n L ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · rw [h, parts_zero hl]
    · rw [parts_step (by omega) hl]
      have := ih (n-min n L) (by omega)
      omega

def lineCost (n q L : ℕ) := 1 + parts n L * (15 + q*11) + q*(9*n)

theorem line_step (hn : 0 < n) (hl : 0 < L) :
    lineCost n q L = 1 + (13+q*(11+9*min n L)) + 1 + lineCost (n-min n L) q L := by
  unfold lineCost
  rw [parts_step hn hl]
  have hb : q*(9*n) = q*(9*min n L) + q*(9*(n-min n L)) := by
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_of_le (min_le_left _ _)]
  rw [hb]
  ring

def stride (n q L : ℕ) := parts n L * q

theorem stride_step (hn : 0 < n) (hl : 0 < L) :
    stride n q L = stride (n-min n L) q L + q := by
  rw [stride, parts_step hn hl, Nat.succ_mul]
  rfl

theorem bit_address {j z : ℕ} (hj : j < n) (hz : z < q) (hl : 0 < L) :
    j/L*q+z < stride n q L := by
  have h : j/L+1 ≤ parts n L := by
    unfold parts
    rw [← Nat.add_div_right _ hl]
    exact Nat.div_le_div_right (by omega)
  exact Address.digit_lt h hz

theorem line_exec (h : Ready s src dst cols rows q L) (hn : s.reg 19 = word b n)
    (hq : q < 2^b) (hl : 0 < L) (hL : L ≤ b) (hsrc : src+n ≤ dst)
    (hd : dst+stride n q L ≤ 2^b) (hn' : n < 2^b) :
    ∃ t, Exec line s (lineCost n q L) t ∧
      Ready t (src+n) (dst+stride n q L) cols rows q L ∧ Outside s t dst (stride n q L) ∧
      ∀ j < n, ∀ z < q, (t.mem (word b (dst+j/L*q+z))).val.testBit (j%L) = true ↔
        s.mem (word b (src+j)) = word b z := by
  induction n using Nat.strong_induction_on generalizing src dst s with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp only [lineCost, stride, parts_zero hl, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
      exact ⟨s,.stop hn,h,fun _ _ => rfl,fun j hj => False.elim (by omega)⟩
    have hn0' : 0 < n := by omega
    rw [stride_step hn0' hl] at hd ⊢
    obtain ⟨u,he,hu,hr,hf,hb⟩ := one h hn hq hL hsrc (by omega) hn'
    obtain ⟨t,ht,hv,ho,hi⟩ := ih (n-min n L) (by omega) hu hr (by omega) (by omega) (by omega)
    rw [line_step hn0' hl]
    refine ⟨t, .more (hn ▸ nonzero hn' hn0') he ht,?_,?_,?_⟩
    · rw [show src+n = src+min n L+(n-min n L) by omega,
          show dst+(stride (n-min n L) q L + q) = dst+q+stride (n-min n L) q L by omega]
      exact hv
    · intro a ha
      exact (ho a (by omega)).trans (hf a (by omega))
    · intro j hj z hz
      by_cases hlow : j < L
      · have hd' : (word b (dst+z)).val = dst+z := word_exact (by omega)
        rw [Nat.div_eq_of_lt hlow, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hlow,
          ho _ (by omega)]
        have hjb : j < b := by omega
        exact (hb z hz ⟨j,hjb⟩).trans (and_iff_right (show j < min n L by omega))
      · have hw : min n L = L := by omega
        have hdiv : j/L = (j-L)/L + 1 := by
          rw [← Nat.add_div_right _ hl, Nat.sub_add_cancel (by omega)]
        have hmod : j%L = (j-L)%L := by
          rw [← Nat.add_mod_right (j-L) L, Nat.sub_add_cancel (by omega)]
        have hdst : dst+j/L*q+z = dst+q+(j-L)/L*q+z := by rw [hdiv,Nat.succ_mul]; omega
        rw [hdst, hmod, hi (j-L) (by omega) z hz]
        have hs' : (word b (src+j)).val = src+j := word_exact (by omega)
        rw [show src+min n L+(j-L)=src+j by omega, hf _ (by omega)]

def ticks (rows cols q L : ℕ) := 1 + rows*(4+lineCost cols q L)

theorem table_exec (h : Ready s src dst cols rows q L)
    (hq : q < 2^b) (hl : 0 < L) (hL : L ≤ b)
    (hsrc : src+rows*cols ≤ dst) (hd : dst+rows*stride cols q L ≤ 2^b)
    (hn : cols < 2^b) (hr : rows < 2^b) :
    ∃ t, Exec table s (ticks rows cols q L) t ∧ Outside s t dst (rows*stride cols q L) ∧
      ∀ i < rows, ∀ j < cols, ∀ z < q,
        (t.mem (word b (dst+i*stride cols q L+j/L*q+z))).val.testBit (j%L) = true ↔
        s.mem (word b (src+i*cols+j)) = word b z := by
  induction rows generalizing src dst s with
  | zero => exact ⟨s,by simpa [ticks,table] using (Exec.stop (c := row) h.count),
      fun _ _ => rfl,fun i hi => False.elim (by omega)⟩
  | succ rows ih =>
    rw [Nat.succ_mul] at hsrc hd
    let u := s.put 19 (s.reg 13)
    have hu : Ready u src dst cols (rows+1) q L :=
      ⟨h.ptr,h.out,h.width,h.alphabet,h.count,h.one,h.lanes⟩
    obtain ⟨v,hv,h₁,h₂,h₃⟩ := line_exec hu h.width hq hl hL (by omega) (by omega) hn
    let t := v.put 15 (Bin.eval .sub (v.reg 15) (v.reg 16))
    have he : Exec row s (1+(lineCost cols q L + 1)) t := .seq .op (.seq hv .op)
    have ht : Ready t (src+cols) (dst+stride cols q L) cols rows q L := by
      refine ⟨h₁.ptr,h₁.out,h₁.width,h₁.alphabet,?_,h₁.one,h₁.lanes⟩
      change Bin.eval .sub (v.reg 15) (v.reg 16) = _
      rw [h₁.count,h₁.one,sub hr (by omega),Nat.add_sub_cancel]
    obtain ⟨w,hw,hout,hbit⟩ := ih ht (by omega) (by omega) (by omega)
    rw [show ticks (rows+1) cols q L =
      1+(1+(lineCost cols q L+1))+1+ticks rows cols q L by
      rw [ticks,ticks,Nat.succ_mul]; omega, Nat.succ_mul]
    refine ⟨w,.more (h.count ▸ nonzero hr (by omega)) he hw,?_,?_⟩
    · intro a ha
      exact (hout a (by omega)).trans (h₂ a (by omega))
    · intro i hi j hj z hz
      cases i with
      | zero =>
        have haddr := bit_address hj hz hl
        have hfit : (word b (dst+j/L*q+z)).val = dst+j/L*q+z := word_exact (by omega)
        simp only [Nat.zero_mul,Nat.add_zero]
        rw [hout _ (by omega)]
        exact h₃ j hj z hz
      | succ i =>
        have hrow := Nat.mul_le_mul_right cols (show i+1 ≤ rows by omega)
        rw [Nat.succ_mul] at hrow
        have hfit : (word b (src+cols+i*cols+j)).val = src+cols+i*cols+j := word_exact (by omega)
        rw [Nat.succ_mul, Nat.succ_mul, show dst+(i*stride cols q L+stride cols q L) =
          dst+stride cols q L+i*stride cols q L by omega,
          show src+(i*cols+cols) = src+cols+i*cols by omega, hbit i (by omega) j hj z hz]
        exact Iff.of_eq (congrArg (fun x => x = word b z) (h₂ _ (by omega)))

theorem ticks_le (hL : 0 < L) (hc : 0 < cols) :
    ticks rows cols q L ≤ 1 + rows*cols*(20 + q*20) := by
  have hp := parts_le (n := cols) hL
  unfold ticks lineCost
  rw [Nat.mul_assoc]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul_right (15+q*11) hp
  exact (show 4+(1+parts cols L*(15+q*11)+q*(9*cols)) ≤
      5*cols+cols*(15+q*11)+q*(9*cols) by omega).trans (le_of_eq (by ring))

end WMI.Packed.Rows
