import WMI.SearchCrossBits

/-!
# One flat command from a resident support rectangle to physical lists

The support rectangle is in [p,p+k*n). Register 44 points to the
higher output arena; all probes, counts and indices are computed.
Per-word cost includes empty records. Each target lane, even stray
padding, can contribute at most one word of output.
-/
namespace WMI.Search.Cross
open WMI.RAM WMI.Search.Lanes

variable {b n p a k q d u : ℕ} {s t y : State b} {xs ys : List ℕ}

structure Args (s : State b) (p n k a d : ℕ) : Prop where
  base : (s.reg 0).val = p
  stripes : (s.reg 6).val = k
  callers : (s.reg 7).val = n
  stride : (s.reg 43).val = 2^d
  dest : s.reg 44 = word b a
  separate : p+k*n ≤ a
  capacity : a+(n*k+k*b) < 2^b
  scale : Scale b d

def cycles (b d n k : ℕ) := 3+(k*(9*n+7)+1)+(2+(n*(12*k+8)+(k*b)*rate d+1))

theorem mask_preserves {clocks : ℕ} (run : Exec Mask.rectangle s clocks t)
    (j : Reg) (hj : 7 ≤ j.val) : t.reg j=s.reg j := by
  have ne (u : Reg) (le : u.val < 7) : j ≠ u := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [Mask.rectangle,Mask.stripe,Mask.code,Mask.body,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

theorem samples_frame {i : Fin b} (space : p+n ≤ a) (hi : a < 2^b)
    (fr : ∀ z : Word b, z.val < a → t.mem z=s.mem z) :
    Mask.samples t i p n = Mask.samples s i p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Mask.samples,Mask.samples,fr _ (by rw [word_exact (by omega)];omega),ih (by omega)]

def Result (s t : State b) (p n k a : ℕ) :=
  t.reg 2 = word b (a+(encode (rows t p n k n)).length) ∧
  Written t a (encode (rows t p n k n)) ∧
  (∀ j < k, ∀ i : Fin b,
    Mask.samples t i (p+j*n) n = Mask.hits false (Mask.samples s i (p+j*n) n)) ∧
  (∀ z : Word b, (z.val < p ∨ p+k*n ≤ z.val) →
    (z.val < a ∨ a+(encode (rows t p n k n)).length ≤ z.val) → t.mem z=s.mem z)

theorem exec (h : Args s p n k a d) :
    ∃ t c, Exec code s c t ∧ c ≤ cycles b d n k ∧ Result s t p n k a := by
  have sep := h.separate
  have high := h.capacity
  have nk : n < 2^b := (h.callers ▸ (s.reg 7).isLt)
  have kk : k < 2^b := (h.stripes ▸ (s.reg 6).isLt)
  let z := execute remember s
  obtain ⟨u,run,frame,mask⟩ := Mask.run_rectangle z p n k
    (by have := h.scale.width;omega) h.base h.callers h.stripes (by omega)
  let y := execute prepare u
  have samples (j : ℕ) (hj : j < k) (i : Fin b) :
      Mask.samples y i (p+j*n) n = Mask.hits false (Mask.samples s i (p+j*n) n) := by
    have hm := Nat.mul_le_mul_right n (show j+1 ≤ k by omega)
    rw [Nat.succ_mul] at hm
    rw [samples_frame (t:=y) (s:=u) (a:=a) (by omega) (by omega) (fun _ _ => rfl),mask j hj,
      samples_frame (t:=z) (s:=s) (a:=a) (by omega) (by omega) (fun _ _ => rfl)]
  have size := bits_le (limited samples)
  have bound : a+(encode (rows y p n k n)).length < 2^b := by
    rw [encode_length,rows_length];omega
  have ready : Matrix y d n p k n a := by
    have wh (i : Reg) (e : ℕ) (hj : (z.reg i).val=e) (lo : 7 ≤ i.val) : u.reg i=word b e := by
      rw [mask_preserves run _ lo,← hj,word_round]
    exact ⟨(congrArg Fin.val (mask_preserves run 43 (by decide))).trans h.stride,
      (mask_preserves run 44 (by decide)).trans h.dest,
      wh 7 n h.callers (by decide),wh 40 p h.base (by decide),wh 41 k h.stripes (by decide),
      wh 42 n h.callers (by decide)⟩
  obtain ⟨t,loop,recorder⟩ := materialize ready h.scale kk le_rfl nk (by omega) bound
  have keep (z : Word b) (hz : z.val < a) : t.mem z=y.mem z := recorder.2.2 _ (.inl hz)
  have same : rows t p n k n = rows y p n k n :=
    rows_frame (by omega) (by omega) keep le_rfl
  refine ⟨t,_,.seq (block_exec _ _) (.seq run (.seq (block_exec _ _) loop)),?_,?_⟩
  · unfold cycles
    rw [show remember.length = 3 from rfl,show prepare.length = 2 from rfl]
    have := Nat.mul_le_mul_right (rate d) size
    omega
  · rw [Result,same]
    refine ⟨recorder.1,recorder.2.1,?_,fun i hi ho => (recorder.2.2 i ho).trans (frame i hi)⟩
    intro j hj i
    have hm := Nat.mul_le_mul_right n (show j+1 ≤ k by omega)
    rw [Nat.succ_mul] at hm
    rw [samples_frame (by omega) (by omega) keep,samples _ hj]

end WMI.Search.Cross
