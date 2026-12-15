import WMI.PivotStrideCopy
import WMI.PackedRows

/-! A runtime strided scalar read, with a contiguous scratch output. -/
namespace WMI.PivotCache.ReverseStride
open WMI.RAM WMI.Packed WMI.Packed.Load WMI.Packed.Walk
variable {b src dst stride n : ℕ} {s t : State b}

def body : List Op :=
  [.load 159 155, .store 156 159, .alu .add 155 155 154,
   .alu .add 156 156 157, .alu .sub 158 158 157]
def code : Cmd := .loop 158 (block body)

structure Ready (s : State b) (src dst stride n : ℕ) : Prop where
  source : s.reg 155 = word b src
  dest : s.reg 156 = word b dst
  one : s.reg 157 = word b 1
  left : s.reg 158 = word b n
  step : s.reg 154 = word b stride

theorem saves (z : Reg) (h : z.val<155 ∨ 159<z.val) :
    Rows.saves z code = true := by
  have ne (r : Reg) (hr : 155≤r.val ∧ r.val≤159) : z≠r := by
    intro eq; subst z; omega
  simp [code,body,block,Rows.saves,Rows.silent,ne 155 (by decide),ne 156 (by decide),
    ne 158 (by decide),ne 159 (by decide)]

theorem exec (A : Ready s src dst stride n) (fit : dst+n≤2^b) (hn : n<2^b)
    (low : ∀ i<n, src+i*stride<dst) :
    ∃ t, Exec code s (1+7*n) t ∧ Outside s t dst n ∧
      ∀ i<n, t.mem (word b (dst+i))=s.mem (word b (src+i*stride)) := by
  induction n generalizing s src dst with
  | zero => exact ⟨s,.stop A.left,fun _ _ => rfl,fun j hj => False.elim (by omega)⟩
  | succ n ih =>
    let u := execute body s
    have H : u.mem = (s.write (word b dst) (s.mem (word b src))).mem := by
      rw [← A.dest,← A.source]
      rfl
    have Q : Ready u (src+stride) (dst+1) stride n := by
      refine ⟨?_,?_,A.one,?_,A.step⟩
      · change Bin.eval .add (s.reg 155) (s.reg 154) = _
        rw [A.source,A.step,wAdd]
      · change Bin.eval .add (s.reg 156) (s.reg 157) = _
        rw [A.dest,A.one,wAdd]
      · change Bin.eval .sub (s.reg 158) (s.reg 157) = _
        rw [A.left,A.one,wSub hn (by omega)]
        rfl
    obtain ⟨t,run,fr,arr⟩ := ih Q (by omega) (by omega) (fun j hj => by
      have p := low (j+1) (by omega)
      rw [Nat.succ_mul] at p
      omega)
    have ex : Exec code s (1+7*(n+1)) t := by
      rw [show 1+7*(n+1)=1+body.length+1+(1+7*n) by simp [body];omega]
      exact .more (A.left ▸ wNonzero hn (by omega)) (block_exec _ _) run
    refine ⟨t,ex,?_,?_⟩
    · intro x hx
      rw [fr x (by omega),H,State.write_ne]
      intro h
      rw [h,word_exact (by omega)] at hx
      omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero,Nat.zero_mul]
        rw [fr _ (Or.inl (by rw [word_exact (by omega)];omega)),H,State.write_eq]
      | succ j =>
        have he : src+(j+1)*stride=src+stride+j*stride := by rw [Nat.succ_mul]; omega
        rw [show dst+(j+1)=dst+1+j by omega,arr j (by omega),H,he,State.write_ne]
        suffices src+(j+1)*stride≠dst by
          intro eq; apply this
          have a := congrArg Fin.val eq
          rw [word_exact (by have := low (j+1) hj; omega), word_exact (by omega)] at a
          exact he.trans a
        exact Nat.ne_of_lt (low (j+1) hj)

end WMI.PivotCache.ReverseStride
