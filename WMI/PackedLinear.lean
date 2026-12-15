import WMI.PackedForm

/-!
# One compiled arithmetic call from coefficient IDs and runtime cursors

The generated form uses the same fixed list of coefficient offsets for
all vector lengths. Every emitted gate and interpreter step is charged.
No gate records need to be present in the starting memory.
-/

namespace WMI.Packed.Form

open WMI.RAM WMI.Packed.Tape WMI.Packed.Affine

variable {F : Type} {m n b q pc a : ℕ} {s t : State b}
variable {p : Pos} {as : List ℕ}

private theorem tick_append (c : Codec F) (gs hs : List (Gate m)) :
    ticks c (gs ++ hs) + 1 = ticks c gs + ticks c hs := by
  induction gs with
  | nil => simp [ticks,Nat.add_comm]
  | cons g gs ih =>
    rw [List.cons_append,ticks,ticks]
    omega

private theorem tick_batch (c : Codec F) (B : Batch m n) :
    ticks c (trace B) = 1+n*(12+cost c+B.op.toNat) := by
  have aux (xs : List (Fin n)) :
      ticks c (xs.map (gate B)) = 1+xs.length*(12+cost c+B.op.toNat) := by
    induction xs with
    | nil => simp [ticks]
    | cons i xs ih =>
      rw [List.map_cons,List.length_cons,ticks,ih,Nat.succ_mul xs.length]
      change 1+(9+(1+cost c+B.op.toNat))+1+_ = _
      omega
  simpa [trace] using aux (List.finRange n)

theorem tick_tape (c : Codec F) (h : Valid m n p as) :
    ticks c (tape m n p as h) = 1+as.length*(n*(25+2*cost c)) := by
  induction as generalizing p with
  | nil => simp [ticks,tape]
  | cons a as ih =>
    have ht := tick_append c (trace (scaleBlock h.1)) (trace (sumBlock h.1))
    rw [tick_batch,tick_batch] at ht
    change ticks c (term h.1) + 1 = 1+n*(12+cost c+1)+(1+n*(12+cost c+0)) at ht
    have hh := tick_append c (term h.1) (tape m n (p.next n) as h.2)
    rw [ih] at hh
    rw [tape,List.length_cons,Nat.succ_mul as.length]
    have he : n*(12+cost c+1) + n*(12+cost c+0) = n*(25+2*cost c) := by ring
    omega

def start (as : List ℕ) : List Op :=
  [.mov 6 20,.lit 7 (2*as.length),.alu .mul 7 7 55]

def launch (c : Codec F) [Semiring F] (as : List ℕ) : Cmd :=
  .seq (block (start as)) (.seq (code c.symbols.length as) (program c (· + ·) (· * ·)))

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

def charge (c : Codec F) (n : ℕ) (as : List ℕ) :=
  6 + as.length*(23+n*(63+2*cost c))

variable [Semiring F]

theorem launch_exec (c : Codec F) (h : Valid m n p as) (r : Ready s p pc n)
    (hl : Layout c m b) (lo : m*c.symbols.length ≤ pc)
    (fit : pc+4*(as.length*(n+n)) ≤ 2^b) :
    ∃ t, Exec (launch c as) s (charge c n as - 1) t ∧
      (∀ a : Word b, m*c.symbols.length ≤ a.val →
        a.val < pc ∨ pc+4*(as.length*(n+n)) ≤ a.val → t.mem a = s.mem a) ∧
      ∀ (lane : Fin b) (v : Values F m), Represents c s lane v →
        Represents c t lane (exec (tape m n p as h) v) := by
  let u := execute (start as) s
  have ru : Ready u p pc n := r
  obtain ⟨w,he,hw,_⟩ := emit_exec c h ru fit
  have h₆ : w.reg 6 = word b pc := (Rows.saved he 6
    (preserves _ _ _ (by decide))).trans r.1
  have h₇ : w.reg 7 = word b (tape m n p as h).length := by
    rw [Rows.saved he 7 (preserves _ _ _ (by decide)),tape_length]
    change Bin.eval .mul (word b (2*as.length)) (s.reg 55) = _
    rw [r.2.2.2.2.2.2,mul,show 2*as.length*n = as.length*(n+n) by ring]
  obtain ⟨t,ht,_,hf,hv⟩ := program_exec (· + ·) (· * ·) (tape m n p as h)
    hl hw.data lo hw.fit h₆ h₇
  have hh := Exec.seq (block_exec (start as) s) (.seq he ht)
  rw [tick_tape,show (start as).length = 3 by rfl] at hh
  have hr : charge c n as - 1 =
      3+(as.length*(23+38*n)+(1+(1+as.length*(n*(25+2*cost c))))) := by
    unfold charge
    rw [Nat.add_comm 6, Nat.add_sub_assoc (by decide)]
    norm_num
    ring
  rw [hr]
  refine ⟨t,hh,?_,?_⟩
  · intro x hx hx'
    exact (hf x hx).trans (hw.frame x (by rwa [tape_length]))
  · intro lane v hv'
    apply hv
    intro i y hy z
    unfold hit
    rw [hw.frame _ (.inl ((hl.bound i z).trans_le lo))]
    exact hv' i y hy z

omit [Semiring F] in
theorem valid_of_space
    (hc : ∀ a ∈ as, p.bank+a < p.dst)
    (hs : p.src+as.length*n ≤ p.dst)
    (ha : ∀ i : Fin n, p.acc+i.val*p.step < p.dst)
    (hm : p.dst+as.length*(n+n) ≤ m) : Valid m n p as := by
  induction as generalizing p with
  | nil => trivial
  | cons a as ih =>
    rw [List.length_cons,Nat.succ_mul] at hs hm
    refine ⟨⟨hc _ List.mem_cons_self,by omega,ha,by omega⟩,ih ?_ ?_ ?_ ?_⟩
    · intro x hx
      have := hc x (List.mem_cons_of_mem a hx)
      simp only [Pos.next]
      omega
    · simp only [Pos.next]
      omega
    · intro i
      simp only [Pos.next, Nat.mul_one]
      omega
    · simp only [Pos.next]
      omega

omit [Semiring F] in
theorem finish_layout : (finish n p as).dst = p.dst+as.length*(n+n) ∧
    (as ≠ [] → (finish n p as).step = 1 ∧ (finish n p as).acc + n = (finish n p as).dst) := by
  induction as generalizing p with
  | nil => simp [finish]
  | cons a as ih =>
    rw [finish,List.length_cons,Nat.succ_mul]
    obtain ⟨hd,ha⟩ := ih (p := p.next n)
    refine ⟨?_,fun _ => ?_⟩
    · rw [hd]
      simp only [Pos.next]; omega
    · by_cases he : as = []
      · subst as; exact ⟨rfl,rfl⟩
      · exact ha he

omit [Semiring F] in
private theorem finish_fit (h : Valid m n p as)
    (ha : ∀ i : Fin n, p.acc+i.val*p.step < m) (i : Fin n) :
    (finish n p as).acc+i.val*(finish n p as).step < m := by
  induction as generalizing p with
  | nil => exact ha i
  | cons a as ih =>
    apply ih h.2
    intro j
    have := h.1.room
    simp only [Pos.next,Nat.mul_one]
    omega

/-- Exact clock for an arbitrary vector length and fixed coefficient list;
the same physical operations establish the dot-product conclusion for
every active lane. All addresses outside both the wire and tape regions
are unchanged. Values assigned to low wires remain represented. -/
theorem launch_run (c : Codec F) (h : Valid m n p as) (r : Ready s p pc n)
    (hl : Layout c m b) (lo : m*c.symbols.length ≤ pc)
    (fit : pc+4*(as.length*(n+n)) ≤ 2^b)
    (ha : ∀ i : Fin n, p.acc+i.val*p.step < m)
    (span : (launch c as).span < 2^b) :
    ∃ t, RAM.run (compile (launch c as)) (charge c n as) (word b 0) s = some t ∧
      (∀ a : Word b, m*c.symbols.length ≤ a.val →
        a.val < pc ∨ pc+4*(as.length*(n+n)) ≤ a.val → t.mem a = s.mem a) ∧
      ∀ (lane : Fin b) (v : Values F m) (coeff : ℕ → F)
        (x : ℕ → Fin n → F) (z : Fin n → F),
        Represents c s lane v → Inputs v p as coeff x z →
        (∀ i : Fin m, i.val < p.dst → ∀ u, v i = some u → Enc c t (base c b i) lane u) ∧
        ∀ i : Fin n, Enc c t
          (word b (((finish n p as).acc+i.val*(finish n p as).step)*c.symbols.length))
          lane (dot coeff x z as i) := by
  obtain ⟨t,he,hf,hr⟩ := launch_exec c h r hl lo fit
  have hex := he.run_compile span
  rw [Nat.sub_add_cancel (show 1 ≤ charge c n as by unfold charge; omega)] at hex
  refine ⟨t,hex,hf,?_⟩
  intro lane v coeff x z hv hi
  obtain ⟨hlow,hval⟩ := tape_effect h hi
  have ht := hr lane v hv
  refine ⟨fun i hi u hu => ht _ _ ((hlow i hi).trans hu),?_⟩
  intro i
  exact ht ⟨_,finish_fit h ha i⟩ _ (hval i _ rfl)

end WMI.Packed.Form
