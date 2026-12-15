import WMI.TensorSelectCopy

/-! Emit the actual selected original row identifier and update the
physical count iff the finite-field residual has a pivot. -/
namespace WMI.TensorPrune.SelectEmit

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Eliminate

variable {F : Type} [Field F] [DecidableEq F] {b q d : ℕ}

def write : List Op := [.store 200 201,.alu .add 202 202 203]
def finish : Cmd := .branch 74 (block write) .skip
def code (e : F ≃ Fin q) : Cmd := .seq (SelectCopy.code e) finish

structure Args (s : State b) (dst label count : ℕ) : Prop where
  dest : s.reg 200 = word b dst
  label : s.reg 201 = word b label
  count : s.reg 202 = word b count
  one : s.reg 203 = word b 1

theorem run_miss {s : State b} (h : s.reg 74 = word b 0) :
    Exec finish s 1 s := .no h .skip

theorem run_hit {s : State b} {dst label count : ℕ}
    (h : Args s dst label count) (flag : s.reg 74 = word b 1) (hf : 1 < 2^b) :
    ∃ t, Exec finish s 4 t ∧
      Args t dst label (count+1) ∧
      t.mem (word b dst) = word b label ∧
      (∀ r : Reg, r≠202 → t.reg r=s.reg r) ∧
      ∀ z : Word b, z≠word b dst → t.mem z=s.mem z := by
  let t := execute write s
  refine ⟨t,.yes (flag ▸ wNonzero hf (by decide)) (block_exec _ _),?_,?_,?_,?_⟩
  · refine ⟨h.dest,h.label,?_,h.one⟩
    change Bin.eval .add (s.reg 202) (s.reg 203) = _
    rw [h.count,h.one,wAdd]
  · change (s.write (s.reg 200) (s.reg 201)).mem (word b dst) = _
    rw [h.dest,h.label,State.write_eq]
  · intro z hz
    change (s.put 202 _).reg z = _
    exact State.put_ne _ _ hz
  · intro z hz
    change (s.write (s.reg 200) (s.reg 201)).mem z = _
    rw [h.dest,State.write_ne _ _ hz]

omit [DecidableEq F] in
theorem keep_copy (e : F ≃ Fin q) (z : Reg) (hz : 187<z.val) :
    Rows.saves z (SelectCopy.code e) = true := by
  simp [SelectCopy.code,SelectRow.program,Rows.saves,
    SelectCopy.copy_saves z (by omega),SelectRow.sweep_saves z hz,ElimCommit.append_saves e z (by omega)]

omit [Field F] [DecidableEq F] in
theorem history_unchanged (e : F ≃ Fin q) {s t : State b} {p i : ℕ}
    {ps : List (Pivot F d)} (h : ElimSweep.History e s p i ps)
    (frame : ∀ a : Word b, (p ≤ a.val ∧ a.val < p+ps.length*d) ∨
      (i ≤ a.val ∧ a.val < i+ps.length) → t.mem a = s.mem a)
    (hp : p+ps.length*d≤2^b) (hi : i+ps.length≤2^b) :
    ElimSweep.History e t p i ps := by
  induction ps generalizing p i with
  | nil => trivial
  | cons a xs ih =>
    simp only [List.length_cons,Nat.succ_mul] at frame hp hi
    refine ⟨?_,?_,ih h.2.2 (fun a hh => frame a (by omega)) (by omega) (by omega)⟩
    · rw [frame _ (Or.inr (by rw [word_exact (by omega)]; omega))]
      exact h.1
    · apply ElimRAM.cells_frame e _ h.2.1
      intro j hj
      have hh : j<d := by simpa using hj
      exact frame _ (Or.inl (by rw [word_exact (by omega)]; omega))

theorem exec (e : F ≃ Fin q) {s : State b} {src x p i times minus inv dst label : ℕ}
    (ps : List (Pivot F d)) (X : Vec F d)
    (copy : WMI.PivotCache.StrideCopy.Ready s src x d) (srcFit : src+d≤2^b)
    (srcSep : src+d≤x ∨ x+d≤src)
    (h : ElimSweep.Args (q:=q) (d:=d) s x p i ps.length times minus)
    (sr : ElimSweep.Room b q d x p i ps.length times minus)
    (cr : ElimCommit.Room b q x (p+ps.length*d) (i+ps.length) d times inv)
    (invReg : s.reg 188=word b inv) (hm : Table e (·*·) s times)
    (hs : Table e (·-·) s minus) (hi : WMI.PivotCache.Append.Inverses e s inv)
    (invSep : x+d ≤ inv ∨ inv+q≤x) (mulSep : x+d≤times ∨ times+q*q≤x)
    (subSep : x+d≤minus ∨ minus+q*q≤x) (subFit : minus+q*q≤2^b)
    (hx : Cells e s src (List.ofFn X)) (hp : ElimSweep.History e s p i ps)
    (part : p+(ps.length+1)*d ≤ i ∨ i+ps.length+1≤p)
    (args : Args s dst label ps.length) (dFit : dst<2^b)
    (dHist : dst<p ∨ p+(ps.length+1)*d≤dst) (dIdx : dst < i ∨ i+ps.length+1≤dst) :
    ∃ t k, Exec (code e) s k t ∧ k≤ElimSweep.ticks d ps.length+27*d+28 ∧
      (∀ a : Word b, a≠word b dst →
        (a.val<x ∨ x+d≤a.val) → (a.val < p+ps.length*d ∨ p+(ps.length+1)*d≤a.val) →
        a.val≠i+ps.length → t.mem a=s.mem a) ∧
      ((choose (reduce ps X)=none ∧ t.reg 74=word b 0 ∧ t.reg 202=word b ps.length ∧
          ElimSweep.History e t p i ps) ∨
        ∃ j : Fin d, choose (reduce ps X)=some j ∧ t.reg 74=word b 1 ∧
          t.reg 72=word b j.val ∧ t.reg 202=word b (ps.length+1) ∧
          t.mem (word b dst)=word b label ∧ ElimSweep.History e t p i (Eliminate.append ps X j)) := by
  obtain ⟨u,k,he,hk,hf,hres⟩ :=
    SelectCopy.exec e ps X copy srcFit srcSep h sr cr invReg hm hs hi invSep mulSep subSep subFit hx hp part
  have keep (z : Reg) (hz : 187 < z.val) := Rows.saved he z (keep_copy _ _ hz)
  have hU : Args u dst label ps.length :=
    ⟨(keep _ (by decide)).trans args.dest,(keep _ (by decide)).trans args.label,
      (keep _ (by decide)).trans args.count,(keep _ (by decide)).trans args.one⟩
  have hmem (a : Word b) (ha : a.val<x ∨ x+d≤a.val)
      (hb : a.val < p+ps.length*d ∨ p+(ps.length+1)*d≤a.val)
      (hc : a.val≠i+ps.length) : u.mem a=s.mem a := by
    apply hf _ ha _ hc
    simp only [Nat.succ_mul] at hb
    omega
  rcases hres with ⟨hm,flag,hist⟩ | ⟨j,hn,flag,hidx,hist⟩
  · exact ⟨u,k+1,.seq he (run_miss flag),by omega,fun a _ => hmem a,
      .inl ⟨hm,flag,hU.count,hist⟩⟩
  · obtain ⟨t,ht,hcount,hd,hregs,hpres⟩ := run_hit hU flag cr.oneFit
    have hHist : ElimSweep.History e t p i (Eliminate.append ps X j) := by
      have hf₀ : p+(Eliminate.append ps X j).length*d≤2^b := by
        simpa [Eliminate.append,List.length_append,Nat.add_mul,Nat.add_assoc] using cr.dstFit
      have hf₁ : i+(Eliminate.append ps X j).length≤2^b := by
        simp only [Eliminate.append,List.length_append,List.length_singleton]
        have := cr.idxFit
        omega
      apply history_unchanged e hist _ hf₀ hf₁
      intro a ha
      apply hpres
      intro hEq
      rw [hEq,word_exact dFit] at ha
      simp only [Eliminate.append,List.length_append,List.length_singleton] at ha
      omega
    refine ⟨t,k+4,.seq he ht,by omega,fun a ha h₀ h₁ h₂ => (hpres a ha).trans (hmem a h₀ h₁ h₂),?_⟩
    exact .inr ⟨j,hn,(hregs 74 (by decide)).trans flag,(hregs 72 (by decide)).trans hidx,hcount.count,hd,hHist⟩

end WMI.TensorPrune.SelectEmit
