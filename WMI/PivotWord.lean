import WMI.PivotCache

/-!
# Fixed scalar Word-RAM cache entry query

The arithmetic table is constant for a fixed field and encoding. This is not
the packed row/column version; the resulting cost is linear in the active
cache length for one entry, including address generation. No table stores
future pivots. Unused capacity is never read.
-/
namespace WMI.PivotCache.Word

open WMI.RAM
variable {F : Type} [Field F] {q b : Nat}

def enc (e : F ≃ Fin q) (b : Nat) (x : F) := word b (e x).val

def address (q base x y : Nat) := base + q*x + y

def Table (e : F ≃ Fin q) (op : F → F → F) (s : State b) (base : Nat) : Prop :=
  ∀ x y, s.mem (word b (address q base (e x).val (e y).val)) = enc e b (op x y)

private theorem add (x y : Nat) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : Nat) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

private theorem dec {x : Nat} (h : x+1 < 2^b) (h1 : 1 < 2^b) :
    Bin.eval .sub (word b (x+1)) (word b 1) = word b x := by
  apply Fin.ext
  simp only [Bin.eval, word_exact h, word_exact h1, word_val]
  rw [show x+1+2^b-1 = x+2^b by omega, Nat.add_mod_right]

private theorem nonzero {x : Nat} (hs : 0 < x) (hf : x < 2^b) :
    word b x ≠ word b 0 := by
  intro h
  have h := congrArg Fin.val h
  rw [word_exact hf, word_exact (by omega : 0 < 2^b)] at h
  omega

/-- Read-only operands, with no requirement that their regions be disjoint. -/
def Cells (e : F ≃ Fin q) (s : State b) : Nat → List F → Prop
  | _, [] => True
  | p, x :: xs => s.mem (word b p) = enc e b x ∧ Cells e s (p+1) xs

omit [Field F] in
theorem Cells.congr {e : F ≃ Fin q} {s t : State b} (h : s.mem = t.mem)
    {p : Nat} {xs : List F} : Cells e s p xs → Cells e t p xs := by
  induction xs generalizing p with
  | nil => intro; trivial
  | cons x xs ih =>
    rintro ⟨hc, hs⟩
    exact ⟨by rwa [← h], ih hs⟩

/-- 60 U cursor; 61 V cursor; 62 term count; 63 accumulator;
64 q; 65 additive table; 66 multiplicative table; 67 constant one.
Only 68, 69 and 70 are scratch. -/
structure Ready (e : F ≃ Fin q) (s : State b) (lp rp k ap mp : Nat) (a : F) : Prop where
  l : s.reg 60 = word b lp
  r : s.reg 61 = word b rp
  count : s.reg 62 = word b k
  accum : s.reg 63 = enc e b a
  qsize : s.reg 64 = word b q
  plus : s.reg 65 = word b ap
  times : s.reg 66 = word b mp
  one : s.reg 67 = word b 1

def dotBody : List Op :=
  [.load 68 60, .load 69 61,
   .alu .mul 70 64 68, .alu .add 70 66 70, .alu .add 70 70 69, .load 68 70,
   .alu .mul 70 64 63, .alu .add 70 65 70, .alu .add 70 70 68, .load 63 70,
   .alu .add 60 60 67, .alu .add 61 61 67, .alu .sub 62 62 67]

def dot : Cmd := .loop 62 (block dotBody)

variable {e : F ≃ Fin q} {s t : State b} {lp rp k ap mp : Nat} {a c d : F}

private theorem advance (h : Ready e s lp rp (k+1) ap mp a)
    (ha : Table e (·+·) s ap) (hm : Table e (·*·) s mp)
    (hc : s.mem (word b lp) = enc e b c) (hd : s.mem (word b rp) = enc e b d)
    (hk : k+1 < 2^b) (h1 : 1 < 2^b) :
    let t := execute dotBody s
    Ready e t (lp+1) (rp+1) k ap mp (a+c*d) ∧ t.mem = s.mem := by
  intro t
  let atM := Bin.eval .add (Bin.eval .add (s.reg 66)
    (Bin.eval .mul (s.reg 64) (s.mem (s.reg 60)))) (s.mem (s.reg 61))
  have hM : s.mem atM = enc e b (c*d) := by
    unfold atM
    rw [h.times, h.qsize, h.l, h.r, hc, hd]
    simp only [enc, mul, add]
    exact hm c d
  refine ⟨⟨?_, ?_, ?_, ?_, h.qsize, h.plus, h.times, h.one⟩, rfl⟩
  · change Bin.eval .add (s.reg 60) (s.reg 67) = _
    rw [h.l, h.one, add]
  · change Bin.eval .add (s.reg 61) (s.reg 67) = _
    rw [h.r, h.one, add]
  · change Bin.eval .sub (s.reg 62) (s.reg 67) = _
    rw [h.count, h.one, dec hk h1]
  · change s.mem (Bin.eval .add (Bin.eval .add (s.reg 65) (Bin.eval .mul (s.reg 64) (s.reg 63)))
      (s.mem atM)) = _
    rw [hM, h.plus, h.qsize, h.accum]
    simp only [enc, mul, add]
    exact ha a (c*d)

/-- Dot product directly interprets the cached terms read from memory. -/
theorem dot_exec {xs ys : List F} (h : Ready e s lp rp xs.length ap mp a)
    (ha : Table e (·+·) s ap) (hm : Table e (·*·) s mp)
    (hl : Cells e s lp xs) (hr : Cells e s rp ys)
    (he : xs.length = ys.length) (hk : xs.length < 2^b) (h1 : 1 < 2^b) :
    ∃ t, Exec dot s (15*xs.length+1) t ∧ t.reg 63 = enc e b (accumulate a xs ys) ∧
      t.mem = s.mem ∧ ∀ i : Reg, (i.val < 60 ∨ 70 < i.val) → t.reg i = s.reg i := by
  induction xs generalizing ys s a lp rp with
  | nil => exact ⟨s, .stop h.count, h.accum, rfl, fun _ _ => rfl⟩
  | cons c xs ih =>
    cases ys with
    | nil => simp at he
    | cons d ys =>
      rw [List.length_cons] at h hk he ⊢
      rw [List.length_cons, Nat.succ.injEq] at he
      obtain ⟨hc, hx⟩ := hl
      obtain ⟨hd, hy⟩ := hr
      let u := execute dotBody s
      obtain ⟨post, hu⟩ := advance h ha hm hc hd hk h1
      obtain ⟨t, run, out, frame, regs⟩ := ih post (by intro x y; rw [hu]; apply ha)
        (by intro x y; rw [hu]; apply hm) (hx.congr hu.symm) (hy.congr hu.symm)
        he (Nat.lt_of_succ_lt hk)
      have nz : s.reg 62 ≠ word b 0 := by
        rw [h.count]; exact nonzero (by omega) hk
      have tick : Exec (block dotBody) s 13 u := block_exec _ _
      rw [show 15*(xs.length+1)+1 = 1+13+1+(15*xs.length+1) by omega]
      refine ⟨t, .more nz tick run, out, frame.trans hu, ?_⟩
      intro i hi
      rw [regs i hi]
      have dif (j : Reg) (a : 60 ≤ j.val) (b : j.val ≤ 70) : i ≠ j := by
        intro he; subst i; omega
      simp only [dotBody, execute_cons, execute_nil, Op.exec]
      repeat rw [State.put_ne _ _ (dif _ (by decide) (by decide))]

/-- Dimensions, pointers and indices can be supplied in registers by
the caller. This fixed prologue generates the permanent baseline address
and both active factor slices without creating query lists. -/
def setup : List Op :=
  [.alu .mul 60 72 71, .alu .add 60 75 60, .alu .mul 61 73 71, .alu .add 61 76 61,
   .alu .mul 70 72 74, .alu .add 70 70 73, .alu .add 70 77 70, .load 63 70, .lit 67 1]

def query : Cmd := .seq (block setup) dot

structure Registers {r n : Nat} (s : State b) (C : Cache F r n)
    (cap pu pv pa ap mp : Nat) (i : Fin r) (j : Fin n) : Prop where
  ubase : s.reg 75 = word b pu
  vbase : s.reg 76 = word b pv
  base : s.reg 77 = word b pa
  row : s.reg 72 = word b i.val
  col : s.reg 73 = word b j.val
  width : s.reg 74 = word b n
  cap : s.reg 71 = word b cap
  terms : s.reg 62 = word b C.history.length
  fsize : s.reg 64 = word b q
  add : s.reg 65 = word b ap
  mul : s.reg 66 = word b mp

/-- Exact Word-RAM refinement for a queried entry. The term capacity
may exceed the active count; the remaining cells may contain garbage. -/
theorem query_exec {r n : Nat} {C : Cache F r n} {cap pu pv pa : Nat}
    {i : Fin r} {j : Fin n} (h : Registers (q := q) s C cap pu pv pa ap mp i j)
    (ha : Table e (·+·) s ap) (hm : Table e (·*·) s mp)
    (hL : Cells e s (pu+i.val*cap) (C.history.map fun o => o.u i))
    (hR : Cells e s (pv+j.val*cap) (C.history.map fun o => o.v j))
    (hA : s.mem (word b (pa+i.val*n+j.val)) = enc e b (C.base i j))
    (hk : C.history.length < 2^b) (h1 : 1 < 2^b) :
    ∃ t, Exec query s (15*C.history.length+10) t ∧ t.reg 63 = enc e b (C.eval i j) ∧
      t.mem = s.mem ∧ ∀ z : Reg, (z.val < 60 ∨ 70 < z.val) → t.reg z = s.reg z := by
  let u := execute setup s
  have hm' : u.mem = s.mem := rfl
  have hReady : Ready e u (pu+i.val*cap) (pv+j.val*cap)
      (C.history.map fun o => o.u i).length ap mp (C.base i j) := by
    refine ⟨?_, ?_, by rw [List.length_map]; exact h.terms, ?_,
      h.fsize, h.add, h.mul, rfl⟩
    · change Bin.eval .add (s.reg 75) (Bin.eval .mul (s.reg 72) (s.reg 71)) = _
      rw [h.ubase, h.row, h.cap, mul, add]
    · change Bin.eval .add (s.reg 76) (Bin.eval .mul (s.reg 73) (s.reg 71)) = _
      rw [h.vbase, h.col, h.cap, mul, add]
    · change s.mem (Bin.eval .add (s.reg 77) (Bin.eval .add (Bin.eval .mul
          (s.reg 72) (s.reg 74)) (s.reg 73))) = _
      rw [h.base, h.row, h.width, h.col, mul, add, add, ← Nat.add_assoc]
      exact hA
  obtain ⟨t, hdo, result, mem, regs⟩ := dot_exec hReady
    (by intro x y; rw [hm']; apply ha) (by intro x y; rw [hm']; apply hm)
    (hL.congr hm'.symm) (hR.congr hm'.symm)
    (by simp only [List.length_map]) (by rwa [List.length_map]) h1
  rw [List.length_map] at hdo
  rw [C.scalar_query] at result
  rw [show 15*C.history.length+10 = 9+(15*C.history.length+1) by omega]
  refine ⟨t, .seq (block_exec setup _) hdo, result, mem.trans hm', ?_⟩
  intro z hz
  rw [regs z hz]
  have dif (j : Reg) (a : 60 ≤ j.val) (b : j.val ≤ 70) : z ≠ j := by
    intro he; subst z; omega
  simp only [u, setup, execute_cons, execute_nil, Op.exec]
  repeat rw [State.put_ne _ _ (dif _ (by decide) (by decide))]

theorem compiled {r n : Nat} {C : Cache F r n} {cap pu pv pa : Nat} {i : Fin r} {j : Fin n}
    (h : Registers (q := q) s C cap pu pv pa ap mp i j)
    (ha : Table e (·+·) s ap) (hm : Table e (·*·) s mp)
    (hL : Cells e s (pu+i.val*cap) (C.history.map fun o => o.u i))
    (hR : Cells e s (pv+j.val*cap) (C.history.map fun o => o.v j))
    (hA : s.mem (word b (pa+i.val*n+j.val)) = enc e b (C.base i j))
    (hk : C.history.length < 2^b) (h1 : 1 < 2^b) (text : query.span < 2^b) :
    ∃ t, run (compile query) (15*C.history.length+11) (word b 0) s = some t ∧
      t.reg 63 = enc e b (C.eval i j) ∧ t.mem = s.mem := by
  obtain ⟨t, run, out, mem, _⟩ := query_exec h ha hm hL hR hA hk h1
  rw [show 15*C.history.length+11 = (15*C.history.length+10)+1 by omega]
  exact ⟨t, run.run_compile text, out, mem⟩

end WMI.PivotCache.Word
