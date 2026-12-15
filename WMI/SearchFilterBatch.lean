import WMI.SearchFilterLoop

/-! # Computing every stripe of the packed support rectangle -/
namespace WMI.Search.Cross.Filter
open WMI.RAM WMI.GX.Bits WMI.GX.Net.Lane

variable {b n p a k q d u w c da r : ℕ} {s t y : State b} {x : Word b}

def available (s : State b) (a c da w j : ℕ) :=
  packet s (a+j*da) (c+j*(1+2*w)) w

theorem packet_frame (ha : a < p) (hc : c+2*w < p) (hp : p < 2^b)
    (fr : ∀ z : Word b, z.val < p → t.mem z=s.mem z) :
    packet t a c w = packet s a c w := by
  have atCell (j : ℕ) (hj : j<p) : t.mem (word b j) = s.mem (word b j) :=
    fr _ (by rw [word_exact (hj.trans hp)];exact hj)
  rw [packet,packet,atCell _ ha,atCell _ (by omega)]
  generalize Support.live _ _ = y
  have keep (j w : ℕ) (lo : j+2*w ≤ p) (x : Word b) : fold t j w x=fold s j w x := by
    induction w generalizing j x with
    | zero => rfl
    | succ w ih =>
      have pair : both t j x = both s j x := by
        rw [both,both,atCell _ (by omega),atCell _ (by omega)]
      rw [fold,fold,pair,ih _ (by omega)]
  exact keep _ _ (by omega) _

theorem run_batch (h : Ready s a c p da w q) (fw : w < 2^b)
    (fit : p+q < 2^b) (zero : a+q*da < p) (data : c+q*(1+2*w) ≤ p) :
    ∃ t, Exec batch s (q*(10*w+13)+1) t ∧ Parser.Frame s t p q ∧
      ∀ j < q, t.mem (word b (p+j)) = available s a c da w j := by
  induction q generalizing s p a c with
  | zero => rw [Nat.zero_mul];exact ⟨s,.stop h.count,fun _ _ => rfl,by simp⟩
  | succ q ih =>
    rw [Nat.succ_mul] at zero data
    have flag : s.reg 66 ≠ word b 0 := by rw [h.count];exact Emit.nz (by omega) (by omega)
    obtain ⟨y,step,next,mem⟩ := packet_step h fw (by omega)
    obtain ⟨t,tail,frame,results⟩ := ih next (by omega) (by omega) (by omega)
    have write (i : Word b) (hi : i.val ≠ p) : y.mem i=s.mem i := by
      rw [mem,State.write_ne]
      intro e;apply hi
      rw [e,word_exact (by omega)]
    refine ⟨t,?_,fun i hi => (frame _ (by omega)).trans (write _ (by omega)),?_⟩
    · rw [show (q+1)*(10*w+13)+1 = 1+(10*w+11)+1+(q*(10*w+13)+1) by
        rw [Nat.succ_mul q];omega]
      exact .more flag step tail
    intro j hj
    cases j with
    | zero =>
      rw [Nat.add_zero,frame _ (.inl (by rw [word_exact (by omega)];omega)),mem,State.write_eq]
      simp [available]
    | succ j =>
      rw [show p+(j+1)=p+1+j by omega,results _ (by omega)]
      unfold available
      have shift (x y : ℕ) : x+(j+1)*y = x+y+j*y := by rw [Nat.succ_mul];omega
      rw [shift a,shift c]
      have h₀ := Nat.mul_le_mul_right da (show j < q by omega).le
      have h₁ := Nat.mul_le_mul_right (1+2*w) (show j+1 ≤ q by omega)
      rw [Nat.succ_mul] at h₁
      exact packet_frame (p:=p) (by omega) (by omega) (by omega)
        (fun i hi => write _ (by omega))

structure Inputs (s : State b) (p n k a d z c da w : ℕ) : Prop extends Args s p n k a d where
  zero : s.reg 60 = word b z
  strideA : s.reg 61 = word b da
  data : s.reg 62 = word b c
  width : (s.reg 63).val = w
  spare : z+(k*n)*da < p
  enough : c+(k*n)*(1+2*w) ≤ p

variable {z : ℕ}

theorem preserve {clocks : ℕ} (run : Exec filter s clocks t)
    (j : Reg) (hj : j.val < 60 ∨ 71 < j.val) : t.reg j=s.reg j := by
  have ne (v : Reg) (lo : 60 ≤ v.val) (hi : v.val ≤ 71) : j ≠ v := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [filter,setup,batch,body,begin,test,lane,finish,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide) (by decide)

theorem run_filter (h : Inputs s p n k a d z c da w) :
    ∃ t, Exec filter s (3+(k*n*(10*w+13)+1)) t ∧ Args t p n k a d ∧
      Parser.Frame s t p (k*n) ∧
      ∀ j < k*n, t.mem (word b (p+j)) = available s z c da w j := by
  have hi := h.capacity
  have sep := h.separate
  have ready : Ready (execute setup s) z c p da w (k*n) := by
    refine ⟨h.zero,h.strideA,h.data,?_,rfl,?_,?_⟩
    · rw [← h.width,word_round];rfl
    · rw [← h.base,word_round];rfl
    · change Bin.eval .mul (s.reg 6) (s.reg 7) = _
      rw [Bin.eval,h.stripes,h.callers]
  obtain ⟨t,e,fr,ans⟩ := run_batch ready (h.width ▸ (s.reg 63).isLt)
    (by omega) h.spare h.enough
  have run : Exec filter s (3+(k*n*(10*w+13)+1)) t := .seq (block_exec _ _) e
  refine ⟨t,run,?_,fr,?_⟩
  · have save := preserve run
    refine ⟨?_,?_,?_,?_,?_,h.separate,h.capacity,h.scale⟩ <;> rw [save _ (by decide)]
    · exact h.base
    · exact h.stripes
    · exact h.callers
    · exact h.stride
    · exact h.dest
  · intro j hj
    rw [ans _ hj,available,available,packet,packet,fold_frame (s:=s) (t:=execute setup s) rfl]
    rfl

end WMI.Search.Cross.Filter
