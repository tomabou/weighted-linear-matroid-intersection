import WMI.CostBoot

/-!
# Reading the implicit identity blocks on the actual machine

Registers 209 and 210 carry the row and logical label, respectively.
Registers 212 and 213 return the encoded entries of both dictionaries.
The code handles arbitrary fixed encodings, including those assigning
nonzero codes to the field zero. All addressing, loads and jumps are
counted. The input buffer may have other working memory after it.
This reader is for the *initial* dictionaries, before any pivot.
-/

namespace WMI.Cost.View

open WMI.RAM WMI.Contract WMI.Cold
variable {F : Type} [Field F] {q b r n d : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b} {i : Fin r} {j : (Fin n ⊕ Fin r) ⊕ Fin r}

def start : List Op := Cold.boot ++ [.alu .lt 216 210 204]
def columns : List Op :=
  [.alu .mul 214 209 204, .alu .add 214 214 210,
   .alu .add 215 205 214, .load 212 215, .alu .add 215 206 214, .load 213 215]

def test : List Op :=
  [.alu .add 214 204 209, .alu .add 215 214 203,
   .alu .eq 214 210 214, .alu .eq 215 210 215, .alu .add 216 214 215]

def emit (k : ℕ) : List Op := [.lit 212 k,.mov 213 212]
def eye (e : F → Fin q) :=
  Cmd.seq (block test) (.branch 216 (block (emit (e 1).val)) (block (emit (e 0).val)))
def code (e : F → Fin q) :=
  Cmd.seq (block start) (.branch 216 (block columns) (eye e))

structure Look (s : State b) (i : Fin r) (j : (Fin n ⊕ Fin r) ⊕ Fin r) : Prop where
  row : s.reg 209 = word b i.val
  col : s.reg 210 = word b (Boot.idx j)
  rows : s.reg 203 = word b r
  cols : s.reg 204 = word b n
  baseL : s.reg 205 = word b (left n)
  baseR : s.reg 206 = word b (right r n)
  original : s.reg 216 = word b (if Boot.idx j < n then 1 else 0)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

private theorem nz (h : 1 < 2^b) : word b 1 ≠ word b 0 := by
  intro he
  have hv := congrArg Fin.val he
  rw [word_exact h,word_val,Nat.zero_mod] at hv
  contradiction

omit [Field F] in
theorem position (h : Boot.Raw s e a d) (hs : Slots.base r n+10*r < 2^b)
    (hi : s.reg 209 = word b i.val) (hj : s.reg 210 = word b (Boot.idx j)) :
    Look (execute start s) i j := by
  have hh : 1 < scratch r n := by unfold scratch right left; omega
  have hp := (Slots.space hs).1
  have hk := Boot.idx_lt j
  have h₀ : s.mem (word b 0) = word b r := by
    rw [h.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(header e a).1]
    rfl
  have h₁ : s.mem (word b 1) = word b n := by
    rw [h.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 1 < 2^b),(header e a).2]
    rfl
  refine ⟨hi,hj,h₀,h₁,?_,?_,?_⟩
  · change Bin.eval .add (word b 2) (s.mem (word b 1)) = _
    rw [h₁,add]; rfl
  · change Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))) = _
    rw [h₁,h₀,add,mul,add]; rfl
  · change Bin.eval .lt (s.reg 210) (s.mem (word b 1)) = _
    rw [hj,h₁,Bin.eval,word_exact (by omega : Boot.idx j < 2^b),word_exact (by omega : n < 2^b)]

theorem test_exact (h : Look s i j) (hs : n+r+r < 2^b) :
    (execute test s).reg 216 =
      word b ((if Boot.idx j = n+i.val then 1 else 0) +
        (if Boot.idx j = n+i.val+r then 1 else 0)) := by
  have hk := Boot.idx_lt j
  change Bin.eval .add (Bin.eval .eq (s.reg 210) (Bin.eval .add (s.reg 204) (s.reg 209)))
    (Bin.eval .eq (s.reg 210) (Bin.eval .add (Bin.eval .add (s.reg 204) (s.reg 209)) (s.reg 203))) = _
  rw [h.col,h.cols,h.row,h.rows,add,add]
  simp (disch := omega) only [show ∀ x y : ℕ, Bin.eval .eq (word b x) (word b y) =
    word b (if (word b x).val = (word b y).val then 1 else 0) by intros; rfl,word_exact,add]

theorem eye_exact (e : F → Fin q) (hq : q ≤ 2^b) (h1 : 1 < 2^b) (v : Prop) [Decidable v]
    (ht : (execute test s).reg 216 = word b (if v then 1 else 0)) :
    ∃ k t, Exec (eye e) s k t ∧ k ≤ 9 ∧ t.mem = s.mem ∧
      (t.reg 212).val = (e (if v then 1 else 0)).val ∧
      (t.reg 213).val = (e (if v then 1 else 0)).val := by
  by_cases hv : v
  · rw [ite_eq_left hv] at ht ⊢
    exact ⟨9,_,Exec.seq (block_exec test s)
      (Exec.yes (by rw [ht]; exact nz h1) (block_exec (emit (e 1).val) _)),le_rfl,rfl,
      word_exact ((e 1).isLt.trans_le hq),word_exact ((e 1).isLt.trans_le hq)⟩
  · rw [ite_eq_right hv] at ht ⊢
    exact ⟨8,_,Exec.seq (block_exec test s) (Exec.no ht (block_exec (emit (e 0).val) _)),
      by decide,rfl,word_exact ((e 0).isLt.trans_le hq),word_exact ((e 0).isLt.trans_le hq)⟩

theorem read (e : F → Fin q) (h : Look s i j) (hs : Slots.base r n+10*r < 2^b)
    (hq : q ≤ 2^b) :
    ∃ k t, Exec (.branch 216 (block columns) (eye e)) s k t ∧ k ≤ 10 ∧ t.mem = s.mem ∧
      (t.reg 212).val = Boot.view s e (left n) i j ∧
      (t.reg 213).val = Boot.view s e (right r n) i j := by
  obtain ⟨hp,h1⟩ := Slots.space hs
  have hv := h.original
  rcases j with (j|j)|j
  · rw [ite_eq_left (by simp only [Boot.idx,Prepare.idx]; omega)] at hv
    have hn : s.reg 216 ≠ word b 0 := by rw [hv]; exact nz (by omega)
    have hc : (execute columns s).reg 214 = word b (cell i j) := by
      change Bin.eval .add (Bin.eval .mul (s.reg 209) (s.reg 204)) (s.reg 210) = _
      rw [h.row,h.cols,h.col,mul,add]; rfl
    refine ⟨8,_,Exec.yes hn (block_exec columns _), by decide,rfl,?_,?_⟩
    · change (s.mem (Bin.eval .add (s.reg 205) ((execute columns s).reg 214))).val = _
      rw [h.baseL,hc,add]; rfl
    · change (s.mem (Bin.eval .add (s.reg 206) ((execute columns s).reg 214))).val = _
      rw [h.baseR,hc,add]; rfl
  · rw [ite_eq_right (by simp only [Boot.idx,Prepare.idx]; omega)] at hv
    have ht : (execute test s).reg 216 = word b (if i=j then 1 else 0) := by
      rw [test_exact h hp]
      congr 1
      change ((if n+j.val = n+i.val then 1 else 0) + (if n+j.val = n+i.val+r then 1 else 0)) =
        (if i=j then 1 else 0)
      split_ifs <;> omega
    obtain ⟨k,t,he,hk,hm,hl,hr⟩ := eye_exact e hq (by omega) (i=j) ht
    exact ⟨1+k,t,Exec.no hv he,by omega,hm,hl,hr⟩
  · rw [ite_eq_right (by simp only [Boot.idx]; omega)] at hv
    have ht : (execute test s).reg 216 = word b (if i=j then 1 else 0) := by
      rw [test_exact h hp]
      congr 1
      change ((if n+r+j.val = n+i.val then 1 else 0) + (if n+r+j.val = n+i.val+r then 1 else 0)) =
        (if i=j then 1 else 0)
      split_ifs <;> omega
    obtain ⟨k,t,he,hk,hm,hl,hr⟩ := eye_exact e hq (by omega) (i=j) ht
    exact ⟨1+k,t,Exec.no hv he,by omega,hm,hl,hr⟩

theorem access (ha : a.admissible d) (h : Boot.Image s e a d (Boot.first ha))
    (hs : Slots.base r n+10*r < 2^b) (hq : q ≤ 2^b)
    (hi : s.reg 209 = word b i.val) (hj : s.reg 210 = word b (Boot.idx j)) :
    ∃ k t, Exec (code e) s k t ∧ k ≤ 20 ∧ t.mem = s.mem ∧
      (t.reg 212).val = (e ((Boot.first ha).initial.A₀ i j)).val ∧
      (t.reg 213).val = (e ((Boot.first ha).initial.A₁ i j)).val := by
  obtain ⟨k,t,he,hk,hm,hl,hr⟩ := read e (position h.raw hs hi hj) hs hq
  exact ⟨10+k,t, Exec.seq (block_exec start _) he,by omega,hm,
    hl.trans (h.matrix i j).1,hr.trans (h.matrix i j).2⟩

end WMI.Cost.View

