import WMI.Contract

/-!
# An end-to-end rank-one program for weighted linear matroid intersection

The special case r = 1 uses exactly the cold encoding, signed weights, flat
ISA and output convention of the general contract. All three arrays are read
from memory, and ties are resolved by keeping the earlier column. The only
field-specific immediate is the code of zero, not assumed to be zero.
-/

namespace WMI.RankOne

open WMI.RAM WMI.Contract

variable {F : Type} [Field F] {q b n : Nat}

/-! ## Fixed program
r0=remaining, r1=one, r2=index, r3=found, r4=best index, r5=best
signed encoding, r6=field zero, r7=n, r8=zero, r9=two. r10..18 are scratch.
-/

def init (z : Nat) : List Op :=
  [.lit 1 1, .lit 6 z, .lit 9 2, .load 7 1, .mov 0 7]

def fetch : List Op :=
  [.alu .add 10 9 2, .load 11 10, .alu .add 10 10 7,
   .load 12 10, .alu .add 10 10 7, .load 13 10]

def test : List Op :=
  [.alu .band 14 11 1, .alu .band 15 5 1,
   .alu .lt 16 11 5, .alu .lt 17 5 11,
   .alu .band 16 16 15, .alu .band 16 16 14,
   .alu .bor 17 17 15, .alu .bxor 14 14 1,
   .alu .band 17 17 14, .alu .bor 16 16 17,
   .alu .eq 17 3 8, .alu .bor 16 16 17,
   .alu .eq 17 12 6, .alu .eq 18 13 6,
   .alu .bor 17 17 18, .alu .bxor 17 17 1, .alu .band 16 16 17]

def keep : List Op := [.mov 3 1, .mov 4 2, .mov 5 11]
def bump : List Op := [.alu .add 2 2 1, .alu .sub 0 0 1]
def body : Cmd :=
  .seq (block (fetch ++ test)) (.seq (.branch 16 (block keep) .skip) (block bump))
def finish : List Op := [.store 8 3, .store 1 4]
def scan (z : Nat) : Cmd := .seq (block (init z)) (.seq (.loop 0 body) (block finish))

/-! ## Boolean semantics of the signed comparison -/

private def bit (b : Nat) (p : Bool) := word b p.toNat

private theorem bit_val (h : 1 < 2^b) (p : Bool) : (bit b p).val = p.toNat :=
  word_exact (by cases p; exact Nat.lt_trans (by decide : 0 < 1) h; exact h)

private theorem bit_true (h : 1 < 2^b) : bit b true ≠ word b 0 := by
  intro he
  have := congrArg Fin.val he
  rw [bit_val h, word_exact (by omega : 0 < 2^b)] at this
  contradiction

private theorem band (h : 1 < 2^b) (p t : Bool) :
    Bin.eval .band (bit b p) (bit b t) = bit b (p && t) := by
  simp only [Bin.eval, bit_val h]
  cases p <;> cases t <;> rfl

private theorem bor (h : 1 < 2^b) (p t : Bool) :
    Bin.eval .bor (bit b p) (bit b t) = bit b (p || t) := by
  simp only [Bin.eval, bit_val h]
  cases p <;> cases t <;> rfl

private theorem neg (h : 1 < 2^b) (p : Bool) :
    Bin.eval .bxor (bit b p) (word b 1) = bit b (!p) := by
  simp only [Bin.eval, bit_val h, word_exact h]
  cases p <;> rfl

private theorem lt {x y : Nat} (hx : x < 2^b) (hy : y < 2^b) :
    Bin.eval .lt (word b x) (word b y) = bit b (decide (x < y)) := by
  simp only [Bin.eval, word_exact hx, word_exact hy]
  by_cases h : x < y <;> simp [h, bit]

private theorem eq {x y : Nat} (hx : x < 2^b) (hy : y < 2^b) :
    Bin.eval .eq (word b x) (word b y) = bit b (decide (x = y)) := by
  simp only [Bin.eval, word_exact hx, word_exact hy]
  by_cases h : x = y <;> simp [h, bit]

private theorem sign (h : 1 < 2^b) {x : Int} (hx : encodeInt x < 2^b) :
    Bin.eval .band (word b (encodeInt x)) (word b 1) = bit b (decide (x < 0)) := by
  simp only [Bin.eval, word_exact hx, word_exact h, Nat.and_one_is_mod]
  by_cases hx' : x < 0 <;> simp [bit, encodeInt, hx']

private def better (one x y : Word b) :=
  let a := Bin.eval .band x one
  let t := Bin.eval .band y one
  Bin.eval .bor (Bin.eval .band (Bin.eval .band (Bin.eval .lt x y) t) a)
    (Bin.eval .band (Bin.eval .bor (Bin.eval .lt y x) t) (Bin.eval .bxor a one))

private theorem better_spec (h : 1 < 2^b) {x y : Int}
    (hx : encodeInt x < 2^b) (hy : encodeInt y < 2^b) :
    better (word b 1) (word b (encodeInt x)) (word b (encodeInt y)) =
      bit b (decide (y < x)) := by
  unfold better
  simp only [sign h hx, sign h hy, lt hx hy, lt hy hx, band h, bor h, neg h]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, encodeInt]
  by_cases h₀ : x < 0 <;> by_cases h₁ : y < 0 <;> simp [h₀, h₁] <;> omega

private def accepts (s : State b) :=
  Bin.eval .band
    (Bin.eval .bor (better (s.reg 1) (s.reg 11) (s.reg 5)) (Bin.eval .eq (s.reg 3) (s.reg 8)))
    (Bin.eval .bxor (Bin.eval .bor (Bin.eval .eq (s.reg 12) (s.reg 6))
      (Bin.eval .eq (s.reg 13) (s.reg 6))) (s.reg 1))

private theorem test_exact (s : State b) : (execute test s).reg 16 = accepts s := rfl

/-! ## Layout -/
variable (e : F ≃ Fin q) (a : Problem F 1 n)

omit [Field F] in
private theorem row (M : Matrix (Fin 1) (Fin n) F) :
    matrixWords e M = List.ofFn (fun i : Fin n => (e (M 0 i)).val) := by
  simp [matrixWords, List.ofFn_succ]

omit [Field F] in
private theorem layout :
    inputWords e a =
      [1,n] ++ List.ofFn (fun i => encodeInt (a.weight i)) ++
      List.ofFn (fun i => (e (a.left 0 i)).val) ++
      List.ofFn (fun i => (e (a.right 0 i)).val) := by
  rw [inputWords, row, row]

omit [Field F] in
theorem data_length : (inputWords e a).length = 2 + n + n + n := by
  rw [layout]
  simp only [List.length_append, List.length_ofFn]
  rfl

omit [Field F] in
private theorem lookup (i : Fin n) :
    (inputWords e a)[2+i.val]? = some (encodeInt (a.weight i)) ∧
    (inputWords e a)[2+i.val+n]? = some (e (a.left 0 i)).val ∧
    (inputWords e a)[2+i.val+n+n]? = some (e (a.right 0 i)).val := by
  rw [layout]
  have h := i.isLt
  have hlen : ([1,n] : List Nat).length = 2 := rfl
  constructor
  · rw [List.getElem?_append_left (by simp only [List.length_append, hlen, List.length_ofFn]; omega),
        List.getElem?_append_left (by simp only [List.length_append, hlen, List.length_ofFn]; omega),
        List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
    simp [h]
  constructor
  · rw [List.getElem?_append_left (by simp only [List.length_append, hlen, List.length_ofFn]; omega),
        List.getElem?_append_right (by simp only [List.length_append, hlen, List.length_ofFn]; omega)]
    simp only [List.length_append, hlen, List.length_ofFn]
    rw [show 2+i.val+n-(2+n) = i.val by omega]
    simp [h]
  · rw [List.getElem?_append_right (by simp only [List.length_append, hlen, List.length_ofFn]; omega)]
    simp only [List.length_append, hlen, List.length_ofFn]
    rw [show 2+i.val+n+n-(2+n+n) = i.val by omega]
    simp [h]

/-! ## A certified, deterministic scan of all labels -/

private structure Fits (b : Nat) : Prop where
  data : 2 + n + n + n ≤ 2^b
  field : q ≤ 2^b
  weight : ∀ j, encodeInt (a.weight j) < 2^b
  zero : (e 0).val < 2^b

private def valid (j : Fin n) : Prop := a.left 0 j ≠ 0 ∧ a.right 0 j ≠ 0

private def value : Option (Fin n) → Int
  | some j => a.weight j
  | none => 0

private def found : Option (Fin n) → Nat
  | some _ => 1
  | none => 0

private def label : Option (Fin n) → Nat
  | some j => j.val
  | none => 0

private structure Wins (i : Nat) (o : Option (Fin n)) : Prop where
  feasible : ∀ j, o = some j → j.val < i ∧ valid a j
  dominates : ∀ j : Fin n, j.val < i → valid a j → o ≠ none ∧ a.weight j ≤ value a o

private def improves (i : Fin n) (o : Option (Fin n)) :=
  valid a i ∧ (value a o < a.weight i ∨ o = none)

private structure Inv (i : Nat) (o : Option (Fin n)) (s : State b) : Prop where
  image : s.mem = (initial (b := b) (inputWords e a)).mem
  rem : s.reg 0 = word b (n-i)
  one : s.reg 1 = word b 1
  pos : s.reg 2 = word b i
  tag : s.reg 3 = word b (found o)
  best : s.reg 4 = word b (label o)
  cost : s.reg 5 = word b (encodeInt (value a o))
  fzero : s.reg 6 = word b (e 0).val
  len : s.reg 7 = word b n
  zero : s.reg 8 = word b 0
  two : s.reg 9 = word b 2

variable {a e} {s : State b} {o : Option (Fin n)}

private theorem Wins.take {i : Fin n} (w : Wins a i.val o) (h : improves a i o) :
    Wins a (i.val + 1) (some i) := by
  constructor
  · intro j hj
    cases hj
    exact ⟨by omega, h.1⟩
  · intro j hj hvalid
    refine ⟨by simp, ?_⟩
    change a.weight j ≤ a.weight i
    by_cases he : j = i
    · exact he ▸ Int.le_refl _
    have g := w.dominates j (by have : j.val ≠ i.val := fun hq => he (Fin.ext hq); omega) hvalid
    rcases h.2 with h' | h'
    · exact g.2.trans (Int.le_of_lt h')
    · exact False.elim (g.1 h')

private theorem Wins.skip {i : Fin n} (w : Wins a i.val o) (h : ¬ improves a i o) :
    Wins a (i.val + 1) o := by
  constructor
  · intro j hj
    obtain ⟨h₁, h₂⟩ := w.feasible _ hj
    exact ⟨by omega, h₂⟩
  · intro j hj hvalid
    by_cases he : j = i
    · subst j
      exact ⟨fun hc => h ⟨hvalid, Or.inr hc⟩,
        le_of_not_gt (fun hc => h ⟨hvalid, Or.inl hc⟩)⟩
    exact w.dominates j (by have : j.val ≠ i.val := fun hq => he (Fin.ext hq); omega) hvalid

private theorem add_words (u v : Nat) :
    Bin.eval .add (word b u) (word b v) = word b (u+v) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem decr {x : Nat} (hx : x < 2^b) (h : 1 < 2^b) (hx' : 0 < x) :
    Bin.eval .sub (word b x) (word b 1) = word b (x-1) := by
  apply Fin.ext
  simp only [Bin.eval, word_exact h, word_exact hx, word_val]
  rw [show x + 2^b - 1 = (x-1) + 2^b by omega, Nat.add_mod_right]

private theorem different {x y : Nat} (hx : x < 2^b) (hy : y < 2^b) (hne : x ≠ y) :
    word b x ≠ word b y := by
  intro hg
  have := congrArg Fin.val hg
  rw [word_exact hx, word_exact hy] at this
  contradiction

private theorem field_eq (h : Fits e a b) (x : F) :
    Bin.eval .eq (word b (e x).val) (word b (e 0).val) =
      bit b (decide (e x = e 0)) := by
  rw [eq (lt_of_lt_of_le (e x).isLt h.field) h.zero]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Fin.val_inj]

private theorem fetch_data {i : Fin n} (h : Fits e a b) (w : Inv e a i.val o s) :
    (execute fetch s).reg 11 = word b (encodeInt (a.weight i)) ∧
    (execute fetch s).reg 12 = word b (e (a.left 0 i)).val ∧
    (execute fetch s).reg 13 = word b (e (a.right 0 i)).val := by
  let p := Bin.eval .add (s.reg 9) (s.reg 2)
  let p' := Bin.eval .add p (s.reg 7)
  let p'' := Bin.eval .add p' (s.reg 7)
  change s.mem p = _ ∧ s.mem p' = _ ∧ s.mem p'' = _
  dsimp only [p'', p', p]
  rw [w.two, w.pos, w.len, add_words, add_words, add_words, w.image]
  obtain ⟨u, v, t⟩ := lookup e a i
  have hdata := h.data
  simp only [initial, State.start, word_exact (by omega : 2+i.val < 2^b),
    word_exact (by omega : 2+i.val+n < 2^b),
    word_exact (by omega : 2+i.val+n+n < 2^b), u, v, t, Option.getD_some, and_self]

private theorem test_spec {i : Fin n} (h : Fits e a b) (w : Inv e a i.val o s) :
    let after := execute (fetch ++ test) s
    (after.reg 16 ≠ word b 0 ↔ improves a i o) := by
  intro after
  have hdata := h.data
  have hb : 1 < 2^b := by omega
  have htag : found o < 2^b := by cases o <;> simp only [found] <;> omega
  have hcost : encodeInt (value a o) < 2^b := by
    cases o with
    | none => change 0 < 2^b; omega
    | some j => exact h.weight j
  obtain ⟨hx, hl, hr⟩ := fetch_data h w
  unfold after
  rw [execute_append, test_exact]
  unfold accepts
  rw [hx, hl, hr]
  change (Bin.eval .band
    (Bin.eval .bor (better (s.reg 1) _ (s.reg 5)) (Bin.eval .eq (s.reg 3) (s.reg 8)))
    (Bin.eval .bxor (Bin.eval .bor (Bin.eval .eq _ (s.reg 6))
      (Bin.eval .eq _ (s.reg 6))) (s.reg 1)) ≠ _ ↔ _)
  rw [w.one, w.cost, w.tag, w.zero, w.fzero,
    better_spec hb (h.weight i) hcost, eq htag (by omega), field_eq h, field_eq h,
    bor hb, bor hb, neg hb, band hb]
  have bit_iff (p : Bool) : bit b p ≠ word b 0 ↔ p = true := by
    cases p
    · simp [bit]
    · simp [bit_true hb]
  rw [bit_iff]
  have ho : found o = 0 ↔ o = none := by cases o <;> simp [found]
  simp [improves, valid, ho, and_comm]

private theorem advance {i : Fin n} (h : Fits e a b) (w : Inv e a i.val o s)
    (v : Wins a i.val o) :
    ∃ (t : State b) (p : Option (Fin n)) (k : Nat), Exec body s k t ∧ k ≤ 30 ∧
      Inv e a (i.val+1) p t ∧ Wins a (i.val+1) p := by
  have hdata := h.data
  have hp : Bin.eval .add (s.reg 2) (s.reg 1) = word b (i.val+1) := by
    rw [w.pos, w.one, add_words]
  have hr : Bin.eval .sub (s.reg 0) (s.reg 1) = word b (n-(i.val+1)) := by
    rw [w.rem, w.one, decr (by omega) (by omega) (by omega)]
    congr 1
  have pre := block_exec (fetch ++ test) s
  have ht := test_spec h w
  by_cases hg : improves a i o
  · have jump : Exec (.branch 16 (block keep) .skip) _ _ _ :=
      Exec.yes (ht.mpr hg) (block_exec keep _)
    have step : Exec body s _ _ := pre.seq (jump.seq (block_exec bump _))
    refine ⟨_, some i, _, step, by decide, ?_, v.take hg⟩
    exact ⟨w.image, hr, w.one, hp, w.one, w.pos, (fetch_data h w).1, w.fzero,
      w.len, w.zero, w.two⟩
  · have jump : Exec (.branch 16 (block keep) .skip) _ _ _ :=
      Exec.no (not_not.mp (mt ht.mp hg)) Exec.skip
    have step : Exec body s _ _ := pre.seq (jump.seq (block_exec bump _))
    refine ⟨_, o, _, step, by decide, ?_, v.skip hg⟩
    exact ⟨w.image, hr, w.one, hp, w.tag, w.best, w.cost, w.fzero, w.len, w.zero, w.two⟩

private theorem sweep (h : Fits e a b) (k i : Nat) (eqn : i+k = n)
    (w : Inv e a i o s) (v : Wins a i o) :
    ∃ (t : State b) (p : Option (Fin n)) (time : Nat), Exec (.loop 0 body) s time t ∧
      time ≤ 32*k + 1 ∧ Inv e a n p t ∧ Wins a n p := by
  induction k generalizing i o s with
  | zero =>
    have hi : i = n := by omega
    subst i
    refine ⟨s, o, 1, .stop ?_, by omega, w, v⟩
    rw [w.rem, Nat.sub_self]
  | succ k ih =>
    have hdata := h.data
    have nonzero : s.reg 0 ≠ word b 0 := by
      rw [w.rem]; exact different (by omega) (by omega) (by omega)
    obtain ⟨s', p, time, step, bound, inv, win⟩ := advance (i := ⟨i, by omega⟩) h w v
    obtain ⟨t, q', rest, loop, budget, inv', win'⟩ :=
      ih (i+1) (by omega) inv win
    exact ⟨t, q', _, .more nonzero step loop, by omega, inv', win'⟩

private theorem start (h : Fits e a b) :
    Inv e a 0 none (execute (init (e 0).val) (initial (b := b) (inputWords e a))) := by
  have hdata := h.data
  have hn : (initial (b := b) (inputWords e a)).mem (word b 1) = word b n := by
    simp only [initial, State.start, word_exact (by omega : 1 < 2^b)]
    rw [layout]
    rfl
  exact ⟨rfl, hn, rfl, rfl, rfl, rfl, rfl, rfl, hn, rfl, rfl⟩

private def answer (o : Option (Fin n)) : Option (Fin 1 → Fin n) := o.map fun j => fun _ => j

private theorem final_output (h : Fits e a b) (w : Inv e a n o s) :
    output b 1 n (execute finish s) (answer o) := by
  have hdata := h.data
  have h₀ : word b 0 ≠ word b 1 := different (by omega) (by omega) (by decide)
  have htag : (execute finish s).mem (word b 0) = word b (found o) := by
    change ((s.write (s.reg 8) (s.reg 3)).write (s.reg 1) (s.reg 4)).mem _ = _
    rw [w.zero, w.one, State.write_ne _ _ h₀, State.write_eq, w.tag]
  cases o with
  | none => exact htag
  | some j =>
    refine ⟨htag, ?_⟩
    intro i
    change (((s.write (s.reg 8) (s.reg 3)).write (s.reg 1) (s.reg 4)).mem (word b (i.val+1))).val = j.val
    rw [show i.val + 1 = 1 by omega, w.one, State.write_eq, w.best]
    exact word_exact (by change j.val < 2^b; omega)

private theorem common (p : Fin 1 → Fin n) :
    WMI.GX.CommonBasis a.left a.right p ↔ valid a (p 0) := by
  simp only [WMI.GX.CommonBasis, Matrix.det_fin_one]
  rfl

private theorem wins_correct (v : Wins a n o) : a.correct (answer o) := by
  cases o with
  | none =>
    change ¬ ∃ p, WMI.GX.CommonBasis a.left a.right p
    rintro ⟨p, hp⟩
    exact (v.dominates (p 0) (p 0).isLt ((common p).mp hp)).1 rfl
  | some j =>
    refine ⟨(common (fun _ => j)).mpr (v.feasible j rfl).2, ?_⟩
    intro p hp
    have h := (v.dominates (p 0) (p 0).isLt ((common p).mp hp)).2
    change a.weight (p 0) ≤ a.weight j at h
    simpa [WMI.GX.total] using h

/-! ## Cold-start correctness, data and word bounds -/

private theorem cold (h : Fits e a b) (fit : (scan (e 0).val).span < 2^b) :
    ∃ (t : Nat) (s : State b) (p : Option (Fin 1 → Fin n)),
      run (compile (scan (e 0).val)) t (word b 0) (initial (inputWords e a)) = some s ∧
      output b 1 n s p ∧ a.correct p ∧ t ≤ 32*n + 9 := by
  have v : Wins a 0 none := by
    constructor
    · intro _ he; contradiction
    · intro _ he; omega
  obtain ⟨t, p, cost, hs, hb, hc, hv⟩ := sweep h n 0 (by omega) (start h) v
  have prog : Exec (scan (e 0).val) (initial (b := b) (inputWords e a)) _ _ :=
    (block_exec (init (e 0).val) _).seq (hs.seq (block_exec finish _))
  refine ⟨_, _, _, prog.run_compile fit, final_output h hc, wins_correct hv, ?_⟩
  change 5 + (cost+2) + 1 ≤ _
  omega

private theorem data_fits (h : Fits e a b) :
    (inputWords e a).length ≤ 2^b ∧ ∀ x ∈ inputWords e a, x < 2^b := by
  rw [data_length, layout]
  refine ⟨h.data, ?_⟩
  have hdata := h.data
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn] at hx
  rcases hx with (((h' | h') | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · omega
  · omega
  · exact h.weight i
  · exact Nat.lt_of_lt_of_le (e _).isLt h.field
  · exact Nat.lt_of_lt_of_le (e _).isLt h.field

def factor (q d : Nat) (p : Program) := overhead p + (d+3+1) + q

theorem enough (q d n : Nat) (p : Program) :
    let b := wordBits (factor q d p) n
    legalCode b p ∧ q ≤ 2^b ∧ (n+2)^(d+3+1) < 2^b := by
  intro b
  have hb : width p (d+3) n ≤ b := by
    apply (width_bounds p (d+3) n).2.trans
    unfold b wordBits factor logUnit
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h : 2 ^ width p (d+3) n ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
  have hq : q ≤ b := by
    unfold b wordBits factor
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨⟨?_, ?_⟩, Nat.le_trans hq Nat.lt_two_pow_self.le, (poly_fits p (d+3) n).trans_le h⟩
  · exact lt_of_le_of_lt (Nat.le_max_left _ _) ((text_fits p (d+3) n).trans_le h)
  intro op ho
  have hv := ((constants_fit ho (d+3) n).1).trans_le h
  cases op with
  | scalar z => cases z <;> first | exact hv | trivial
  | jz _ _ | jump _ => exact hv
  | halt => trivial

private theorem scale_fit {d : Nat} (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d)
    (hq : q ≤ 2^b) (h : (n+2)^(d+3+1) < 2^b) : Fits e a b := by
  have h2 : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2
  have hab : 4*(n+2) ≤ (n+2)^(d+3+1) := by
    apply (Nat.mul_le_mul_right _ h2).trans
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hwt : 4*(n+2)^d ≤ (n+2)^(d+3+1) := by
    apply (Nat.mul_le_mul_right _ h2).trans
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨by omega, hq, ?_, lt_of_lt_of_le (e 0).isLt hq⟩
  intro j
  have := encodeInt_le (a.weight j)
  have := hw j
  have : 0 < (n+2)^d := Nat.pow_pos (by omega)
  omega

/-- One actual bytecode program, all column counts, all signed weights under
the bound. Does not need row-rank promises, including the all-zero case.
The time bound counts every instruction through and including HALT. -/
theorem rank_one (e : F ≃ Fin q) (d : Nat) :
    let c := compile (scan (e 0).val)
    let C := factor q d c
    0 < C ∧ ∀ (n : Nat) (a : Problem F 1 n), (∀ j, (a.weight j).natAbs ≤ (n+2)^d) →
      let b := wordBits C n
      let data := inputWords e a
      legalCode b c ∧ data.length ≤ 2^b ∧ (∀ x ∈ data, x < 2^b) ∧
      ∃ (t : Nat) (s : State b) (p : Option (Fin 1 → Fin n)),
        run c t (word b 0) (initial data) = some s ∧
        output b 1 n s p ∧ a.correct p ∧ t ≤ 32*n + 9 := by
  intro c C
  refine ⟨by unfold C factor; omega, ?_⟩
  intro n a hw b data
  obtain ⟨legal, hq, hp⟩ := enough q d n c
  have h : Fits e a b := scale_fit hw hq hp
  have hcode := legal.1
  unfold c at hcode
  rw [compile_length] at hcode
  exact ⟨legal, (data_fits h).1, (data_fits h).2, cold h (Nat.lt_of_succ_lt hcode)⟩

/-- Exactly the rank-one specialization of the project's public contract. -/
theorem uniform_one (e : F ≃ Fin q) (d : Nat) (ε : ℝ) :
    ∃ (code : Program) (cword ctime : Nat), 0 < cword ∧ 0 < ctime ∧
      ∀ (n : Nat) (a : Problem F 1 n), a.admissible d →
        let b := wordBits cword n
        let data := inputWords e a
        legalCode b code ∧ data.length ≤ 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
        ∃ (t : Nat) (s : State b) (p : Option (Fin 1 → Fin n)),
          run code t (word b 0) (initial data) = some s ∧
          output b 1 n s p ∧ a.correct p ∧
          (t : ℝ) ≤ (ctime : ℝ) * n * (1 : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  obtain ⟨pos, ok⟩ := rank_one e d
  refine ⟨compile (scan (e 0).val), _, 41, pos, by decide, ?_⟩
  intro n a ha b data
  obtain ⟨legal, size, words, t, s, p, hr, ho, hc, ht⟩ := ok n a ha.2.2.1
  refine ⟨legal, size, words, t, s, p, hr, ho, hc, ?_⟩
  have hn := ha.2.1
  have htime : t ≤ 41*n := by omega
  rw [Real.one_rpow, mul_one]
  exact_mod_cast htime
end WMI.RankOne
