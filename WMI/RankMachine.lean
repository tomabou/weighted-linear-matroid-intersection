import WMI.Compiler
import WMI.RankCompression

/-!
# In-place rank scan for sorted Hungarian keys

This is a fixed instruction sequence, independent of the field, number of
endpoints and word width. Registers 0 and 1 initially contain the base address
and number of cells. The scan preserves cells outside this region. Sorting
the keys and scattering back to the endpoint labels are separate operations.
-/
namespace WMI.RankMachine

open WMI.RAM

variable {b : Nat} {s t : State b} {p n i prev rank x : Nat} {xs : List Nat}

def Cells (s : State b) : Nat → List Nat → Prop
  | _, [] => True
  | p, x :: xs => (s.mem (word b p)).val = x ∧ Cells s (p+1) xs

private theorem Cells.frame (h : Cells s p xs) (hp : p + xs.length < 2^b)
    (hf : ∀ a : Word b, p ≤ a.val → t.mem a = s.mem a) : Cells t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons y ys ih =>
    rw [List.length_cons] at hp
    obtain ⟨hy, ht⟩ := h
    refine ⟨?_, ih ht (by omega) (fun a ha => hf a (by omega))⟩
    rw [hf (word b p) (by rw [word_exact (by omega : p < 2^b)]; exact Nat.le_refl _)]
    exact hy

def Frame (s t : State b) (p n : Nat) : Prop :=
  ∀ a : Word b, a.val < p ∨ p + n ≤ a.val → t.mem a = s.mem a

/-- r0=cursor, r1=count, r2=index, r3=previous key, r4=rank,
r5=one, r6=current key, r7=tie flag. -/
def setup : List Op := [.lit 2 0, .lit 3 0, .lit 4 0, .lit 5 1]
def fetch : List Op := [.load 6 0, .alu .eq 7 6 3]
def choose : Cmd := .branch 7 .skip (.op (.mov 4 2))
def commit : List Op := [.mov 3 6, .store 0 4, .alu .add 0 0 5,
    .alu .sub 1 1 5, .alu .add 2 2 5]
def body : Cmd := .seq (block fetch) (.seq choose (block commit))
def code : Cmd := .seq (block setup) (.loop 1 body)

private structure Ready (s : State b) (p n i prev rank : Nat) : Prop where
  cursor : s.reg 0 = word b p
  count : s.reg 1 = word b n
  index : s.reg 2 = word b i
  lastKey : s.reg 3 = word b prev
  lastRank : s.reg 4 = word b rank
  one : s.reg 5 = word b 1

private theorem inc (hi : i < 2^b) (hb : 1 < 2^b) :
    Bin.eval .add (word b i) (word b 1) = word b (i+1) := by
  simp only [Bin.eval, word_exact hi, word_exact hb]

private theorem dec (hn : n + 1 < 2^b) (hb : 1 < 2^b) :
    Bin.eval .sub (word b (n+1)) (word b 1) = word b n := by
  simp only [Bin.eval, word_exact hn, word_exact hb]
  apply Fin.ext
  rw [word_val, word_val, show n + 1 + 2^b - 1 = n + 2^b by omega, Nat.add_mod_right]

private theorem nonzero {k : Nat} (hk : k < 2^b) (h : 0 < k) :
    word b k ≠ word b 0 := by
  intro e
  have := congrArg Fin.val e
  rw [word_exact hk, word_exact (by omega : 0 < 2^b)] at this
  omega

private theorem one (hr : Ready s p (n+1) i prev rank)
    (hc : (s.mem (word b p)).val = x) (hp : p + (n+1) < 2^b)
    (hi : i + (n+1) < 2^b) (hv : prev < 2^b) :
    let k := if x = prev then rank else i
    ∃ t : State b, Exec body s 9 t ∧ Ready t (p+1) n (i+1) x k ∧
      t.mem = (s.write (word b p) (word b k)).mem := by
  intro k
  have hb : 1 < 2^b := by omega
  let f := execute fetch s
  have hf : f.reg 7 = word b (if x = prev then 1 else 0) := by
    change Bin.eval .eq (s.mem (s.reg 0)) (s.reg 3) = _
    rw [hr.cursor, hr.lastKey, Bin.eval, word_exact hv, hc]
  have hload : s.mem (s.reg 0) = word b x := by
    rw [hr.cursor, ← hc, word_round]
  have hbch : ∃ u : State b, Exec choose f 2 u ∧
      Ready u p (n+1) i prev k ∧ u.reg 6 = word b x ∧ u.mem = s.mem := by
    by_cases hx : x = prev
    · rw [ite_eq_left hx] at hf
      refine ⟨f, .yes (by rw [hf]; exact nonzero hb (by decide)) .skip, ?_, hload, rfl⟩
      simp only [k, ite_eq_left hx]; exact ⟨hr.cursor, hr.count, hr.index, hr.lastKey, hr.lastRank, hr.one⟩
    · rw [ite_eq_right hx] at hf
      refine ⟨_, .no hf .op, ?_, hload, rfl⟩
      simp only [k, ite_eq_right hx]; exact ⟨hr.cursor, hr.count, hr.index, hr.lastKey, hr.index, hr.one⟩
  obtain ⟨u, hu, h, h6, hm⟩ := hbch
  refine ⟨execute commit u, .seq (block_exec fetch s) (.seq hu (block_exec commit u)), ?_, ?_⟩
  · constructor
    · change Bin.eval .add (u.reg 0) (u.reg 5) = _
      rw [h.cursor, h.one, inc (by omega) hb]
    · change Bin.eval .sub (u.reg 1) (u.reg 5) = _
      rw [h.count, h.one, dec (by omega) hb]
    · change Bin.eval .add (u.reg 2) (u.reg 5) = _
      rw [h.index, h.one, inc (by omega) hb]
    · exact h6
    · exact h.lastRank
    · exact h.one
  · change (u.write (u.reg 0) (u.reg 4)).mem = _
    rw [h.cursor, h.lastRank]
    simp only [State.write, hm]

private def sweep (i prev rank : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let k := if x = prev then rank else i
    k :: sweep (i+1) x k xs

private theorem sweep_eq (i prev rank x : Nat) (xs : List Nat) :
    sweep i prev rank (x :: xs) = rankStream i (if x = prev then rank else i) (x :: xs) := by
  induction xs generalizing i prev rank x with
  | nil => rfl
  | cons y ys ih =>
    rw [sweep, rankStream, ih]
    simp only [eq_comm (a := y) (b := x)]

private theorem process (hr : Ready s p xs.length i prev rank)
    (hc : Cells s p xs) (hp : p + xs.length < 2^b)
    (hi : i + xs.length < 2^b) (hv : prev < 2^b) (hk : rank ≤ i) :
    ∃ t : State b, Exec (.loop 1 body) s (11 * xs.length + 1) t ∧
      Cells t p (sweep i prev rank xs) ∧ Frame s t p xs.length := by
  induction xs generalizing s p i prev rank with
  | nil => exact ⟨s, .stop hr.count, trivial, fun _ _ => rfl⟩
  | cons y ys ih =>
    rw [List.length_cons] at hr hp hi ⊢
    obtain ⟨hy, ht⟩ := hc
    have hyb : y < 2^b := hy ▸ (s.mem (word b p)).isLt
    let k := if y = prev then rank else i
    have hki : k ≤ i := by unfold k; split <;> omega
    have hn : s.reg 1 ≠ word b 0 := by
      rw [hr.count]
      exact nonzero (by omega) (by omega)
    obtain ⟨u, hu, hu', hm⟩ := one hr hy hp hi hv
    have hf (a : Word b) (ha : a.val ≠ p) : u.mem a = s.mem a := by
      rw [hm, State.write_ne]
      intro he
      exact ha (by rw [he, word_exact (by omega : p < 2^b)])
    have hut : Cells u (p+1) ys := ht.frame (by omega) (fun a ha => hf a (by omega))
    obtain ⟨t, hrun, hout, hframe⟩ :=
      ih hu' hut (by omega) (by omega) hyb (by change k ≤ i+1; omega)
    rw [show 11 * (ys.length + 1) + 1 = 1 + 9 + 1 + (11 * ys.length + 1) by omega]
    refine ⟨t, .more hn hu hrun, ?_, ?_⟩
    · rw [sweep]
      refine ⟨?_, hout⟩
      rw [hframe _ (Or.inl (by rw [word_exact (by omega : p < 2^b)]; omega)),
          hm, State.write_eq]
      exact word_exact (by change k < 2^b; omega)
    · intro a ha
      exact (hframe a (by omega)).trans (hf a (by omega))

/-- Four setup instructions, one final loop test, eleven instructions per cell.
No assumptions on scratch register values, prior rank or previous key. -/
theorem scan (hc : Cells s p xs) (hp : p + xs.length < 2^b)
    (base : s.reg 0 = word b p) (len : s.reg 1 = word b xs.length) :
    ∃ t : State b, Exec code s (11 * xs.length + 5) t ∧
      Cells t p (rankStream 0 0 xs) ∧ Frame s t p xs.length := by
  have hr : Ready (execute setup s) p xs.length 0 0 0 := ⟨base, len, rfl, rfl, rfl, rfl⟩
  have hcell : Cells (execute setup s) p xs := hc.frame hp (fun _ _ => rfl)
  obtain ⟨t, ht, ho, hf⟩ := process hr hcell hp (by omega) (by omega) (Nat.le_refl _)
  have heq : sweep 0 0 0 xs = rankStream 0 0 xs := by
    cases xs with
    | nil => rfl
    | cons x xs => simp [sweep_eq]
  rw [heq] at ho
  rw [show 11 * xs.length + 5 = 4 + (11 * xs.length + 1) by omega]
  exact ⟨t, .seq (block_exec setup s) ht, ho, hf⟩

/-- A complete flat counted program for the sorted rank-compression *kernel*.
The additional instruction is the halt. Only the input interval is overwritten. -/
theorem sorted_run {keys : List Nat} (hs : xs.Pairwise (· ≤ ·)) (h : xs.Perm keys)
    (hc : Cells s p xs) (hp : p + xs.length < 2^b)
    (base : s.reg 0 = word b p) (len : s.reg 1 = word b xs.length)
    (fit : code.span < 2^b) :
    ∃ t : State b, run (compile code) (11 * xs.length + 6) (word b 0) s = some t ∧
      Cells t p (xs.map (compress keys)) ∧ Frame s t p xs.length := by
  obtain ⟨t, ht, ho, hf⟩ := scan hc hp base len
  rw [rankStream_correct h hs] at ho
  exact ⟨t, ht.run_compile fit, ho, hf⟩

end WMI.RankMachine
