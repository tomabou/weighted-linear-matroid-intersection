import WMI.TensorElimCommit
import WMI.TensorElimSweep

/-! Connect the scalar normalization pass to the chronological table used
by the elimination sweep. No leaf-controller or table producer is assumed. -/
namespace WMI.TensorPrune.ElimCommit
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Eliminate

variable {F : Type} [Field F] {b q d : ℕ} {e : F ≃ Fin q} {s t : State b}
variable {x p i times inv minus : ℕ}

inductive VecOutcome (e : F ≃ Fin q) (s t : State b) (p i : ℕ) (X : Vec F d) : Prop
  | miss (hz : X = 0) (flag : t.reg 74 = word b 0) (unchanged : t.mem = s.mem)
  | hit (j : Fin d) (nonzero : X j ≠ 0)
      (zeros : ∀ k : Fin d, k.val < j.val → X k = 0)
      (flag : t.reg 74 = word b 1) (pivot : t.reg 72 = word b j.val)
      (stored : t.mem (word b i) = word b j.val)
      (row : Cells e t p (List.ofFn (fun k => (X j)⁻¹ * X k)))

theorem vector (e : F ≃ Fin q) (X : Vec F d)
    (A : Args s x p i d times inv) (R : Room b q x p i d times inv)
    (HX : Cells e s x (List.ofFn X)) (T : Table e (·*·) s times)
    (I : WMI.PivotCache.Append.Inverses e s inv) :
    ∃ t ticks, Exec (code e) s ticks t ∧ ticks ≤ 20*d+17 ∧
      Frame s t p i d ∧ VecOutcome e s t p i X := by
  let xs := List.ofFn X
  have hlen : xs.length = d := by simp [xs]
  obtain ⟨t,k,run,cost,frame,res⟩ := line e (xs:=xs) (hlen ▸ A) (hlen ▸ R) HX T I
  refine ⟨t,k,run,by simpa [hlen] using cost,by simpa [hlen] using frame,?_⟩
  cases res with
  | miss hz flag same =>
    refine .miss (funext fun a => ?_) flag same
    let j : Fin xs.length := ⟨a.val,by rw [hlen]; exact a.isLt⟩
    simpa [xs,j] using hz j
  | hit j hnz earlier flag pivot stored row =>
    let j' : Fin d := ⟨j.val,by simpa [hlen] using j.isLt⟩
    refine .hit j' (by simpa [xs,j'] using hnz) (fun a ha => ?_) flag pivot stored ?_
    · let a' : Fin xs.length := ⟨a.val,by rw [hlen]; exact a.isLt⟩
      simpa [xs,a'] using earlier a' ha
    · have eq : xs.map (xs[j.val]⁻¹ * ·) =
          List.ofFn (fun k => (X j')⁻¹ * X k) := by
        apply List.ext_get
        · simp [xs]
        · intro k hk h'
          simp [xs,j']
      exact eq ▸ row

omit [Field F] in
theorem history_append {ps : List (Pivot F d)} {P : Pivot F d} (H : ElimSweep.History e s p i ps)
    (part : p+(ps.length+1)*d ≤ i ∨ i+ps.length+1 ≤ p)
    (endP : p+(ps.length+1)*d ≤ 2^b) (endI : i+ps.length < 2^b)
    (frame : Frame s t (p+ps.length*d) (i+ps.length) d)
    (pivot : t.mem (word b (i+ps.length)) = word b P.1.val)
    (cell : Cells e t (p+ps.length*d) (List.ofFn P.2)) :
    ElimSweep.History e t p i (ps++[P]) := by
  induction ps generalizing p i with
  | nil => exact ⟨by simpa using pivot,by simpa using cell,trivial⟩
  | cons a as ih =>
    have hlen : p+d+as.length*d = p+(a::as).length*d := by
      simp [Nat.succ_mul,Nat.add_assoc,Nat.add_comm d]
    have hidx : i+1+as.length = i+(a::as).length := by
      simp [Nat.add_assoc,Nat.add_comm 1]
    have hpp : p+d+(as.length+1)*d=p+((a::as).length+1)*d := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega
    refine ⟨?_,?_,ih H.2.2 (by rw [hpp,hidx]; omega) (by rw [hpp]; exact endP)
      (by rwa [hidx]) (by rwa [hlen,hidx]) (by rwa [hidx]) (by rwa [hlen])⟩
    · have hi : i < 2^b := by omega
      rw [frame _ (by rw [word_exact hi]; simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at part ⊢; omega)
        (by rw [word_exact hi]; simp only [List.length_cons];omega)]
      exact H.1
    · apply ElimRAM.cells_frame e _ H.2.1
      intro c hc
      have hc' : c < d := by simpa using hc
      have hfit : p+c < 2^b := by simp only [List.length_cons,Nat.succ_mul] at endP;omega
      apply frame
      · rw [word_exact hfit]
        simp only [List.length_cons,Nat.succ_mul]
        omega
      · rw [word_exact hfit]
        simp only [List.length_cons,Nat.succ_mul] at part ⊢
        omega

/-- The sweep has advanced both history cursors to the unique inactive slot.
The inverse ROM pointer is a persistent argument in r188. -/
def fromSweep : List Op :=
  [.mov 60 181,.mov 61 182,.mov 62 183,.mov 63 185,.mov 64 174,.mov 65 188]

def appendProgram (e : F ≃ Fin q) : Cmd := .seq (block fromSweep) (code e)

theorem append_saves (e : F ≃ Fin q) (z : Reg) (hz : z.val < 60 ∨ 77 < z.val) :
    Rows.saves z (appendProgram e) = true := by
  have neq (d : Reg) (lo : 60 ≤ d.val) (hi : d.val ≤ 65) : z ≠ d := by
    intro h; subst d; omega
  simp [appendProgram,fromSweep,block,Rows.saves,Rows.silent,saves e z (by omega),
    neq 60 (by decide) (by decide),neq 61 (by decide) (by decide),neq 62 (by decide) (by decide),
    neq 63 (by decide) (by decide),neq 64 (by decide) (by decide),neq 65 (by decide) (by decide)]

theorem append_args (H : ElimSweep.Args (q:=q) (d:=d) s x p i 0 times minus)
    (I : s.reg 188=word b inv) :
    Args (execute fromSweep s) x p i d times inv :=
  ⟨H.xPtr,H.rowPtr,H.idxPtr,H.width,H.mulPtr,I⟩

/-- The table invariant after the charged append is the exact chronological
history with the residual row normalized using its own first pivot. -/
theorem append_from_sweep (e : F ≃ Fin q) (ps : List (Pivot F d)) (X : Vec F d)
    (A : ElimSweep.Args (q:=q) (d:=d) s x (p+ps.length*d) (i+ps.length) 0 times minus)
    (I : s.reg 188=word b inv)
    (R : Room b q x (p+ps.length*d) (i+ps.length) d times inv)
    (HX : Cells e s x (List.ofFn (reduce ps X)))
    (T : Table e (·*·) s times) (Inv : WMI.PivotCache.Append.Inverses e s inv)
    (old : ElimSweep.History e s p i ps)
    (part : p+(ps.length+1)*d ≤ i ∨ i+ps.length+1 ≤ p) :
    ∃ t ticks, Exec (appendProgram e) s ticks t ∧ ticks ≤ 20*d+23 ∧
      Frame s t (p+ps.length*d) (i+ps.length) d ∧
      ((reduce ps X=0 ∧ t.reg 74=word b 0 ∧ t.mem=s.mem) ∨
        ∃ j : Fin d, reduce ps X j ≠ 0 ∧
          (∀ k : Fin d, k.val < j.val → reduce ps X k = 0) ∧
          t.reg 74=word b 1 ∧ t.reg 72=word b j.val ∧
          ElimSweep.History e t p i (Eliminate.append ps X j)) := by
  let v := execute fromSweep s
  obtain ⟨t,k,run,cost,frame,result⟩ := vector e (reduce ps X) (append_args A I) R
    (Cells.congr (s:=s) (t:=v) rfl HX) (show Table e (·*·) v times from T)
    (show WMI.PivotCache.Append.Inverses e v inv from Inv)
  have fr : Frame s t (p+ps.length*d) (i+ps.length) d := frame
  refine ⟨t,6+k,.seq (block_exec _ _) run,by omega,fr,?_⟩
  cases result with
  | miss h flag same => exact .inl ⟨h,flag,same⟩
  | hit j h zs flag idx stored row =>
    refine .inr ⟨j,h,zs,flag,idx,?_⟩
    unfold Eliminate.append
    refine history_append old part ?_ R.idxFit fr stored ?_
    · simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using R.dstFit
    change Cells _ _ _ (List.ofFn (fun k => (reduce ps X j)⁻¹ * reduce ps X k))
    exact row

end WMI.TensorPrune.ElimCommit
