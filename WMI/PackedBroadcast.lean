import WMI.PackedRight

/-!
# Broadcasting constants and raw left-hand entries into every lane

A scalar equality returns either zero or one. Its modular negation gives
the equivalent full-width mask. Both loops are real instructions. The
first loop reads no matrix entries: it enumerates constant field codes.
The second reads the row-major left matrix.
-/
namespace WMI.Packed.Broadcast
open WMI.RAM WMI.Packed.Load

variable {b src dst n z q : ℕ} {s t : State b}

def one : List Op :=
  [.alu .eq 38 36 37, .alu .sub 38 34 38, .store 31 38,
   .alu .add 31 31 35, .alu .add 37 37 35, .alu .sub 33 33 35]

def inner : Cmd := .loop 33 (block one)

private theorem inc (i : ℕ) :
    Bin.eval .add (word b i) (word b 1) = word b (i+1) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem dec (h : n+1 < 2^b) :
    Bin.eval .sub (word b (n+1)) (word b 1) = word b n := by
  rw [Bin.eval, word_exact h, word_exact (show 1 < 2^b by omega)]
  apply Fin.ext
  rw [word_val,word_val,show n + 1 + 2^b - 1 = n + 2^b by omega,Nat.add_mod_right]

private theorem nz (h : n+1 < 2^b) : word b (n+1) ≠ word b 0 := by
  intro he
  have hev := congrArg Fin.val he
  rw [word_exact h,word_exact (show 0 < 2^b by omega)] at hev
  omega

private theorem mask (x y : Word b) (h : 1 < 2^b) (l : Fin b) :
    (Bin.eval .sub (word b 0) (Bin.eval .eq x y)).val.testBit l.val = true ↔ x = y := by
  rw [Bin.eval, Bin.eval, word_exact (show 0 < 2^b by omega), Nat.zero_add]
  by_cases he : x = y
  · rw [ite_eq_left (congrArg Fin.val he), word_exact h,
      word_exact (show 2^b-1 < 2^b by omega), Nat.testBit_two_pow_sub_one]
    simp [he,l.isLt]
  · rw [ite_eq_right (show x.val ≠ y.val from fun e => he (Fin.ext e)),
      word_exact (show 0 < 2^b by omega)]
    simp [he]

private theorem inner_exec (hd : dst+n ≤ 2^b) (hn : n < 2^b)
    (hdst : s.reg 31 = word b dst) (hcount : s.reg 33 = word b n)
    (hzero : s.reg 34 = word b 0) (hone : s.reg 35 = word b 1)
    (hz : s.reg 37 = word b z) :
    ∃ t, Exec inner s (1+8*n) t ∧ t.reg 31 = word b (dst+n) ∧
      Outside s t dst n ∧
      ∀ j < n, ∀ l : Fin b, (t.mem (word b (dst+j))).val.testBit l.val = true ↔
        s.reg 36 = word b (z+j) := by
  induction n generalizing s dst z with
  | zero => exact ⟨s,.stop hcount,hdst,fun _ _ => rfl,fun j hj => False.elim (by omega)⟩
  | succ n ih =>
    let u := execute one s
    have h₁ : u.reg 31 = word b (dst+1) := by
      change Bin.eval .add (s.reg 31) (s.reg 35) = _
      rw [hdst, hone, inc]
    have h₂ : u.reg 33 = word b n := by
      change Bin.eval .sub (s.reg 33) (s.reg 35) = _
      rw [hcount,hone,dec hn]
    have h₃ : u.reg 37 = word b (z+1) := by
      change Bin.eval .add (s.reg 37) (s.reg 35) = _
      rw [hz, hone, inc]
    have hm : u.mem = (s.write (word b dst)
        (Bin.eval .sub (word b 0) (Bin.eval .eq (s.reg 36) (word b z)))).mem := by
      rw [← hdst,← hzero,← hz]
      rfl
    have hd' : (word b dst).val = dst := word_exact (by omega)
    obtain ⟨t,ht,htd,ho,hbit⟩ := ih (by omega) (by omega) h₁ h₂ hzero hone h₃
    rw [show 1+8*(n+1) = 1+one.length+1+(1+8*n) by simp [one]; omega,
      show dst+(n+1)=dst+1+n by omega]
    refine ⟨t,.more (hcount ▸ nz hn) (block_exec _ _) ht,htd,?_,?_⟩
    · intro x hx
      have hne : x ≠ word b dst := by intro he; subst x; omega
      rw [ho _ (by omega), hm, State.write_ne _ _ hne]
    · intro j hj l
      cases j with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, ho _ (by omega), hm, State.write_eq]
        exact mask _ _ (by omega) l
      | succ j =>
        rw [show dst+(j+1) = dst+1+j by omega, show z+(j+1) = z+1+j by omega]
        exact hbit j (by omega) l

def before (raw : Bool) (q : ℕ) : List Op :=
  [if raw then .load 36 30 else .mov 36 30, .lit 33 q, .lit 37 0]
def after : List Op := [.alu .add 30 30 35, .alu .sub 32 32 35]
def item (raw : Bool) (q : ℕ) : Cmd :=
  .seq (block (before raw q)) (.seq inner (block after))
def fill (raw : Bool) (q : ℕ) : Cmd := .loop 32 (item raw q)

structure Ready (s : State b) (src dst n : ℕ) : Prop where
  input : s.reg 30 = word b src
  output : s.reg 31 = word b dst
  length : s.reg 32 = word b n
  zero : s.reg 34 = word b 0
  one : s.reg 35 = word b 1

def entry (raw : Bool) (s : State b) (i : ℕ) :=
  if raw then s.mem (word b i) else word b i

private theorem step (raw : Bool) (h : Ready s src dst (n+1)) (hd : dst+q ≤ 2^b)
    (hn : n+1 < 2^b) (hq : q < 2^b) :
    ∃ t, Exec (item raw q) s (6+8*q) t ∧ Ready t (src+1) (dst+q) n ∧ Outside s t dst q ∧
      ∀ j < q, ∀ l : Fin b, (t.mem (word b (dst+j))).val.testBit l.val = true ↔
        entry raw s src = word b j := by
  let v := execute (before raw q) s
  have h₀ : v.reg 36 = entry raw s src := by cases raw <;> simp [v,before,Op.exec,h.input,entry]
  have hv : v.reg 31 = word b dst := by cases raw <;> exact h.output
  have hv₁ : v.reg 34 = word b 0 := by cases raw <;> exact h.zero
  have hv₂ : v.reg 35 = word b 1 := by cases raw <;> exact h.one
  obtain ⟨u,he,hd',ho,hb⟩ := inner_exec (s := v) (z := 0) hd hq hv rfl hv₁ hv₂ rfl
  have hu : Exec (.seq (block (before raw q)) inner) s (3 + (1+8*q)) u :=
    .seq (block_exec _ _) he
  have fix (i : Reg) (hh : i.val = 30 ∨ i.val = 32 ∨ i.val = 34 ∨ i.val = 35) :
      u.reg i = s.reg i := by
    rcases hh with h'|h'|h'|h'
    · rw [show i = 30 from Fin.ext h']; exact Rows.saved hu 30 (by cases raw <;> rfl)
    · rw [show i = 32 from Fin.ext h']; exact Rows.saved hu 32 (by cases raw <;> rfl)
    · rw [show i = 34 from Fin.ext h']; exact Rows.saved hu 34 (by cases raw <;> rfl)
    · rw [show i = 35 from Fin.ext h']; exact Rows.saved hu 35 (by cases raw <;> rfl)
  have hone := (fix 35 (by decide)).trans h.one
  rw [show 6+8*q = (before raw q).length + ((1+8*q)+after.length) by
    simp [before,after]; omega]
  refine ⟨execute after u,.seq (block_exec _ _) (.seq he (block_exec _ _)),
    ⟨?_,hd',?_,(fix 34 (by decide)).trans h.zero,hone⟩,?_,?_⟩
  · change Bin.eval .add (u.reg 30) (u.reg 35) = _
    rw [hone,fix 30 (by decide),h.input,inc]
  · change Bin.eval .sub (u.reg 32) (u.reg 35) = _
    rw [hone,fix 32 (by decide),h.length,dec hn]
  · have hm : v.mem = s.mem := by cases raw <;> rfl
    intro x hx
    exact (ho x hx).trans (congrFun hm x)
  · intro j hj l
    have hi := hb j hj l
    rw [h₀,Nat.zero_add] at hi
    exact hi

def ticks (q n : ℕ) := 1+n*(8+8*q)

theorem fill_exec (raw : Bool) (h : Ready s src dst n)
    (hsrc : raw = true → src+n ≤ dst) (hd : dst+n*q ≤ 2^b)
    (hn : n < 2^b) (hq : q < 2^b) :
    ∃ t, Exec (fill raw q) s (ticks q n) t ∧ t.reg 31 = word b (dst+n*q) ∧
      Outside s t dst (n*q) ∧
      ∀ i < n, ∀ j < q, ∀ l : Fin b,
        (t.mem (word b (dst+i*q+j))).val.testBit l.val = true ↔
          entry raw s (src+i) = word b j := by
  induction n generalizing src dst s with
  | zero =>
    simp only [ticks,Nat.zero_mul,Nat.add_zero]
    exact ⟨s,.stop h.length,h.output,fun _ _ => rfl,fun i hi => False.elim (by omega)⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hd
    obtain ⟨u,hu,hr,ho,hb⟩ := step raw h (by omega) hn hq
    obtain ⟨v,hv,hv',ho',hb'⟩ := ih hr (fun he => by have := hsrc he; omega) (by omega) (by omega)
    rw [show ticks q (n+1) = 1+(6+8*q)+1+ticks q n by unfold ticks; rw [Nat.succ_mul]; omega,
      Nat.succ_mul n q, show dst+(n*q+q)=dst+q+n*q by omega]
    refine ⟨v,.more (h.length ▸ nz hn) hu hv,hv',?_,?_⟩
    · intro x hx
      exact (ho' x (by omega)).trans (ho x (by omega))
    · intro i hi j hj l
      cases i with
      | zero =>
        have hj' : (word b (dst+j)).val = dst+j := word_exact (by omega)
        simp only [Nat.zero_mul,Nat.add_zero]
        rw [ho' _ (by omega)]
        exact hb j hj l
      | succ i =>
        rw [Nat.succ_mul i q, show dst+(i*q+q)=dst+q+i*q by omega,
          show src+(i+1)=src+1+i by omega,hb' i (by omega) j hj l]
        cases raw with
        | false => rfl
        | true =>
          have := hsrc rfl
          have hx : (word b (src+1+i)).val = src+1+i := word_exact (by omega)
          simp only [entry, ↓reduceIte]
          rw [ho _ (by omega)]

def prime (q : ℕ) : List Op :=
  [.lit 30 0, .mov 31 28, .lit 32 q, .lit 34 0, .lit 35 1]

def reset : List Op := [.mov 30 26, .mov 32 27]

def prepare (q : ℕ) : Cmd :=
  .seq (block (prime q)) (.seq (fill false q) (.seq (block reset) (fill true q)))

def time (q n : ℕ) := 5+(ticks q q+(2+ticks q n))

private theorem eq_code {x y : ℕ} (hx : x < 2^b) (hy : y < 2^b) :
    word b x = word b y ↔ y = x := by
  constructor
  · intro he
    have hv := congrArg Fin.val he
    rw [word_exact hx,word_exact hy] at hv
    exact hv.symm
  · rintro rfl; rfl

open WMI.Packed.RowMajor
variable {F : Type} {p k a : ℕ}

def Raw (e : F ≃ Fin q) (s : State b) (src : ℕ) (A : Matrix (Fin p) (Fin k) F) :=
  ∀ i j, s.mem (word b (src+(i.val*k+j.val))) = word b (e (A i j)).val

theorem prepare_exec (e : F ≃ Fin q) (A : Matrix (Fin p) (Fin k) F)
    (hraw : Raw e s src A)
    (hi : s.reg 26 = word b src) (hn : s.reg 27 = word b (p*k))
    (hout : s.reg 28 = word b (a*q)) (hsrc : src+p*k ≤ a*q)
    (hq : q < 2^b) (hm : p*k < 2^b) (hd : rightStart a p k q ≤ 2^b) :
    ∃ t, Exec (prepare q) s (time q (p*k)) t ∧
      Outside s t (a*q) (q*q+p*k*q) ∧
      (∀ l : Fin b, ∀ x : F, Enc (Image.codec e) t (word b ((a+(e x).val)*q)) l x) ∧
      (∀ l : Fin b, ∀ i j,
        Enc (Image.codec e) t (word b ((a+q+i.val*k+j.val)*q)) l (A i j)) := by
  have hd' : a*q+q*q+p*k*q ≤ 2^b := by
    rw [← Nat.add_mul,← Nat.add_mul]
    exact hd
  let v := execute (prime q) s
  have hv : Ready v 0 (a*q) q := ⟨rfl,hout,rfl,rfl,rfl⟩
  obtain ⟨u,hu,hu',ho,hc⟩ := fill_exec false hv (by simp) (by omega) hq hq
  let z := execute reset u
  have h₀ : Ready z src (a*q+q*q) (p*k) :=
    ⟨(Rows.saved hu 26 rfl).trans hi,hu',(Rows.saved hu 27 rfl).trans hn,
      (Rows.saved hu 34 rfl).trans hv.zero,(Rows.saved hu 35 rfl).trans hv.one⟩
  obtain ⟨t,ht,_,ho',hb⟩ := fill_exec true h₀ (by omega) hd' hm hq
  refine ⟨t, .seq (block_exec _ _) (.seq hu (.seq (block_exec _ _) ht)), ?_, ?_, ?_⟩
  · intro x hx
    exact (ho' x (by omega)).trans (ho x (by omega))
  · intro l x y
    have hlt := Address.digit_lt (e x).isLt (e y).isLt
    unfold Address.digit at hlt
    have hz : (word b (a*q+(e x).val*q+(e y).val)).val = a*q+(e x).val*q+(e y).val :=
      word_exact (by omega)
    rw [hit, slot_word, Nat.add_mul, ho' _ (by omega)]
    change (u.mem _).val.testBit _ = true ↔ _
    rw [hc _ (e x).isLt _ (e y).isLt l,entry, ite_eq_right (by decide), Nat.zero_add,
      eq_code ((e x).isLt.trans hq) ((e y).isLt.trans hq)]
    exact ⟨fun h => e.injective (Fin.ext h), by rintro rfl; rfl⟩
  · intro l i j y
    have hj : i.val*k+j.val < p*k := Address.digit_lt i.isLt j.isLt
    have hz : (word b (src+(i.val*k+j.val))).val = src+(i.val*k+j.val) := word_exact (by omega)
    have hr : (a+q+i.val*k+j.val)*q = a*q+q*q+(i.val*k+j.val)*q := by ring
    rw [hit,slot_word,hr,hb _ hj _ (e y).isLt l, entry, ite_eq_left rfl]
    change u.mem _ = _ ↔ _
    rw [ho _ (by omega)]
    change s.mem _ = _ ↔ _
    rw [hraw i j, eq_code ((e (A i j)).isLt.trans hq) ((e y).isLt.trans hq)]
    exact ⟨fun h => e.injective (Fin.ext h), by rintro rfl; rfl⟩

end WMI.Packed.Broadcast
