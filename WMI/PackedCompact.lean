import WMI.PackedLinear

/-!
# Appending a contiguous result vector after a generated linear form

The extra stream adds a broadcast zero to the final accumulator. It places
the result in a caller-specified interval; the scratch vector bank may then
be reused. No intermediate interpreter pass is necessary.
-/
namespace WMI.Packed.Form

open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Affine

variable {F : Type} {m n b q pc lit dest : ℕ} {s : State b}
variable {p : Pos} {as : List ℕ}

structure Output (m n : ℕ) (p : Pos) (lit dest : ℕ) : Prop where
  endFit : dest+n ≤ m
  litFit : lit < m
  source : ∀ i : Fin n, p.acc+i.val*p.step < m
  litSep : ∀ i : Fin n, lit ≠ dest+i.val
  dataSep : ∀ i j : Fin n, p.acc+i.val*p.step ≠ dest+j.val

theorem output_of_space (hz : lit < dest)
    (hd : dest+n ≤ p.dst) (hroom : p.dst+as.length*(n+n) ≤ m)
    (hi : ∀ i : Fin n, p.acc+i.val*p.step < p.dst)
    (hs : as = [] → ∀ i j : Fin n, p.acc+i.val*p.step ≠ dest+j.val) :
    Output m n (finish n p as) lit dest := by
  obtain ⟨hf,hf'⟩ := finish_layout (n := n) (p := p) (as := as)
  refine ⟨by omega, by omega, ?_, fun i => by omega, ?_⟩
  · intro i
    by_cases ha : as = []
    · subst as
      simp only [finish]
      exact (hi i).trans_le (by omega)
    obtain ⟨h₀,h₁⟩ := hf' ha
    rw [h₀,Nat.mul_one]
    omega
  · intro i j
    cases as with
    | nil => exact hs rfl i j
    | cons a as =>
      obtain ⟨h₀,h₁⟩ := hf' (by simp)
      rw [List.length_cons,Nat.succ_mul] at hf
      rw [h₀,Nat.mul_one]
      omega

def outputBatch (ho : Output m n p lit dest) : Batch m n where
  op := false
  p := ⟨lit,p.acc,dest⟩
  d := ⟨0,p.step,1⟩
  l := fun _ => ⟨lit,ho.litFit⟩
  r := fun i => ⟨_,ho.source i⟩
  out := fun i => ⟨dest+i.val,by have := ho.endFit; omega⟩
  left := by intros; simp
  right := by intros; rfl
  dest := by intros; simp
  inj := by intro i j h; simp at h; omega
  sepL := fun _ j => Fin.ne_of_val_ne (ho.litSep j)
  sepR := fun i j => Fin.ne_of_val_ne (ho.dataSep i j)

def moveRegs : List Op :=
  [.lit 21 0,.mov 22 56,.mov 23 53,.mov 24 57,.lit 28 0,.mov 29 54,.lit 30 1,.mov 31 55]

def compact (q : ℕ) := Cmd.seq (block moveRegs) (stream q)

def compactCode (q : ℕ) (as : List ℕ) := Cmd.seq (code q as) (compact q)

def compactTape (h : Valid m n p as) (ho : Output m n (finish n p as) lit dest) :=
  tape m n p as h ++ trace (outputBatch ho)

theorem compact_length (h : Valid m n p as) (ho : Output m n (finish n p as) lit dest) :
    (compactTape h ho).length = as.length*(n+n)+n := by
  rw [compactTape,List.length_append,tape_length,trace_length]

theorem compact_preserves (q : ℕ) (as : List ℕ) (z : Reg)
    (hz : z.val < 20 ∨ (31 < z.val ∧ z.val < 51) ∨ 54 < z.val) :
    Rows.saves z (compactCode q as) = true := by
  rw [compactCode,Rows.saves,preserves q as z hz,Bool.true_and]
  simp only [compact,moveRegs,stream,emit,advance,block,
    Rows.saves,Rows.silent,Bool.and_eq_true,bne_iff_ne,ne_eq,Fin.ext_iff]
  norm_num
  repeat' apply And.intro
  all_goals omega

theorem compact_exec (c : Codec F) (ho : Output m n p lit dest)
    (r : Ready s p pc n) (hz : s.reg 56 = word b lit) (hd : s.reg 57 = word b dest)
    (fit : pc+4*n ≤ 2^b) :
    ∃ t, Exec (compact c.symbols.length) s (9+19*n) t ∧
      Written c s t pc (trace (outputBatch ho)) := by
  let B := outputBatch ho
  let u := execute moveRegs s
  have hu : Prep u pc B.op B.p B.d (trace B).length := by
    rw [trace_length]
    obtain ⟨h₀,_,_,_,h₁,h₂,h₃⟩ := r
    exact ⟨h₀,rfl,hz,h₁,hd,rfl,h₂,rfl,h₃⟩
  obtain ⟨t,ht,hw⟩ := stream_exec c (pattern B) hu (by rwa [trace_length])
  rw [trace_length] at ht
  rw [show 9+19*n=moveRegs.length+(1+19*n) by simp [moveRegs]; omega]
  exact ⟨t,.seq (block_exec _ _) ht,hw.fit,hw.data,fun x hx => hw.frame x hx,hw.cursor⟩

theorem compactCode_exec (c : Codec F) (h : Valid m n p as)
    (ho : Output m n (finish n p as) lit dest) (r : Ready s p pc n)
    (hz : s.reg 56 = word b lit) (hd : s.reg 57 = word b dest)
    (fit : pc+4*(as.length*(n+n)+n) ≤ 2^b) :
    ∃ t, Exec (compactCode c.symbols.length as) s (as.length*(23+38*n)+(9+19*n)) t ∧
      Written c s t pc (compactTape h ho) := by
  obtain ⟨u,hu,hw,hr⟩ := emit_exec c h r (by omega)
  obtain ⟨t,ht,hv⟩ := compact_exec c ho hr
    ((Rows.saved hu 56 (preserves _ _ _ (by decide))).trans hz)
    ((Rows.saved hu 57 (preserves _ _ _ (by decide))).trans hd) (by omega)
  rw [← tape_length h] at hv
  exact ⟨t,.seq hu ht,hw.append hv⟩

variable [Semiring F]

private theorem output_frame (ho : Output m n p lit dest)
    (v : Values F m) (i : Fin m) (he : i.val < dest ∨ dest+n ≤ i.val) :
    exec (trace (outputBatch ho)) v i = v i := by
  let B := outputBatch ho
  have hh (xs : List (Fin n)) (u : Values F m) :
      exec (xs.map (gate B)) u i = u i := by
    induction xs generalizing u with
    | nil => rfl
    | cons j xs ih =>
      have hne : i ≠ B.out j := Fin.ne_of_val_ne (by change i.val ≠ dest+j.val; omega)
      exact (ih ((gate B j).step (· + ·) (· * ·) u)).trans (by simp [gate,Gate.step,hne])
  exact hh _ v

/-- Below the scratch area, the result interval is the only change.
This suffices to reuse scratch across the rows of a coefficient table. -/
theorem compact_effect (h : Valid m n p as)
    (ho : Output m n (finish n p as) lit dest)
    {v : Values F m} {c : ℕ → F} {x : ℕ → Fin n → F} {z : Fin n → F}
    (hi : Inputs v p as c x z) (hl : lit < p.dst) (hz : At v lit 0) :
    let t := exec (compactTape h ho) v
    (∀ i : Fin m, i.val < p.dst → i.val < dest ∨ dest+n ≤ i.val → t i = v i) ∧
      ∀ i : Fin n, At t (dest+i.val) (dot c x z as i) := by
  obtain ⟨hf,hout⟩ := tape_effect h hi
  let u := exec (tape m n p as h) v
  let B := outputBatch ho
  have he : exec (compactTape h ho) v = exec (trace B) u := by
    simp [exec,compactTape,eval,u,B]
  rw [he]
  refine ⟨fun i hi hn => (output_frame ho u i hn).trans (hf i hi),?_⟩
  intro i j hj
  have hh := eval_trace B (· + ·) (· * ·) u (fun _ => (0:F)) (dot c x z as)
    (fun _ => hf.at_eq hl hz _ rfl) (fun i => hout i _ rfl) i
  rw [show j = B.out i from Fin.ext hj]
  change exec (trace B) u (B.out i) = some (0 + dot c x z as i) at hh
  rwa [zero_add] at hh

end WMI.Packed.Form
