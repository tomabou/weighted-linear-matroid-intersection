import WMI.TensorSelectRow
import WMI.PivotStrideCopy

/-! Copy one immutable scalar row to the candidate region, then perform
the fixed checked greedy selection step. -/
namespace WMI.TensorPrune.SelectCopy

open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.PivotCache.Word WMI.PivotCache WMI.PivotCache.StrideCopy
open WMI.TensorPrune.Eliminate

variable {F : Type} [Field F] [DecidableEq F] {b q d : ℕ}

def code (e : F ≃ Fin q) : Cmd := .seq StrideCopy.code (SelectRow.program e)

theorem copy_saves (z : Reg) (hz : 159 < z.val) :
    Rows.saves z StrideCopy.code = true := by
  have ne (j : Reg) (h : j.val ≤ 159) : z ≠ j := fun h' => by rw [h'] at hz; omega
  simp [StrideCopy.code,StrideCopy.body,Rows.saves,Rows.silent,block,
    ne 155 (by decide),ne 156 (by decide),ne 158 (by decide),ne 159 (by decide)]

omit [Field F] [DecidableEq F] in
theorem prep (e : F ≃ Fin q) {s : State b} {src x : ℕ} (X : Vec F d)
    (h : Ready s src x d) (hS : src+d ≤ 2^b) (hD : x+d ≤ 2^b)
    (hf : d < 2^b) (sep : src+d≤x ∨ x+d≤src)
    (cells : Cells e s src (List.ofFn X)) :
    ∃ u, Exec StrideCopy.code s (1+7*d) u ∧ Row.Frame s u x d ∧
      Cells e u x (List.ofFn X) ∧ (∀ z : Reg, 159<z.val → u.reg z=s.reg z) := by
  obtain ⟨t,he,hc,_⟩ := StrideCopy.copy_exec h hS hD hf sep
  have mapped {xs : List F} {p q : ℕ} (hrow : Cells e s p xs)
      (eq : ∀ j < xs.length, t.mem (word b (q+j)) = s.mem (word b (p+j))) :
      Cells e t q xs := by
    induction xs generalizing p q with
    | nil => trivial
    | cons a xs ih =>
      refine ⟨?_,?_⟩
      · simpa using (eq 0 (by simp)).trans hrow.1
      · apply ih hrow.2
        intro j hj
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using eq (j+1) (by simpa using hj)
  exact ⟨t,he,hc.frame,mapped cells (fun j hj => hc.values _ (by simpa using hj)),
    fun z hz => Rows.saved he z (copy_saves _ hz)⟩

theorem exec (e : F ≃ Fin q) {s : State b} {src x p i times minus inv : ℕ}
    (ps : List (Pivot F d)) (X : Vec F d)
    (copy : Ready s src x d) (srcFit : src+d ≤ 2^b) (srcSep : src+d≤x ∨ x+d≤src)
    (h : ElimSweep.Args (q:=q) (d:=d) s x p i ps.length times minus)
    (sr : ElimSweep.Room b q d x p i ps.length times minus)
    (cr : ElimCommit.Room b q x (p+ps.length*d) (i+ps.length) d times inv)
    (invReg : s.reg 188=word b inv)
    (hm : Table e (·*·) s times) (hs : Table e (·-·) s minus)
    (hi : WMI.PivotCache.Append.Inverses e s inv)
    (invSep : x+d ≤ inv ∨ inv+q ≤ x)
    (mulSep : x+d ≤ times ∨ times+q*q ≤ x)
    (subSep : x+d ≤ minus ∨ minus+q*q ≤ x) (subFit : minus+q*q ≤ 2^b)
    (hx : Cells e s src (List.ofFn X)) (hp : ElimSweep.History e s p i ps)
    (part : p+(ps.length+1)*d ≤ i ∨ i+ps.length+1≤p) :
    ∃ t k, Exec (code e) s k t ∧ k ≤ ElimSweep.ticks d ps.length+27*d+24 ∧
      SelectRow.Frame s t x (p+ps.length*d) (i+ps.length) d ∧
      ((choose (reduce ps X)=none ∧ t.reg 74=word b 0 ∧ ElimSweep.History e t p i ps) ∨
      ∃ j : Fin d, choose (reduce ps X)=some j ∧ t.reg 74=word b 1 ∧ t.reg 72=word b j.val ∧
        ElimSweep.History e t p i (Eliminate.append ps X j)) := by
  obtain ⟨u,hu,hf,huX,keep⟩ := prep e X copy srcFit cr.srcFit cr.countFit srcSep hx
  have huA : ElimSweep.Args (q:=q) (d:=d) u x p i ps.length times minus :=
    ⟨(keep _ (by decide)).trans h.xPtr,(keep _ (by decide)).trans h.rowPtr,
      (keep _ (by decide)).trans h.idxPtr,(keep _ (by decide)).trans h.remaining,
      (keep _ (by decide)).trans h.width,(keep _ (by decide)).trans h.one,
      (keep _ (by decide)).trans h.mulPtr,(keep _ (by decide)).trans h.subPtr,
      (keep _ (by decide)).trans h.fieldSize⟩
  have hmu := ElimRAM.preserves_table e (·*·) cr.mulFit mulSep hf hm
  have hsu := ElimRAM.preserves_table e (·-·) subFit subSep hf hs
  have hiu : WMI.PivotCache.Append.Inverses e u inv := by
    intro v
    rw [hf]
    · exact hi v
    · have := (e v).isLt
      have := cr.invFit
      rw [word_exact (by omega)]
      omega
  have hhist := ElimSweep.keep_history e hp sr.rowsFit sr.idsFit sr.rowSep sr.idxSep hf
  obtain ⟨t,k,ht,hk,hframe,hres⟩ := SelectRow.exec e ps X huA sr cr
    ((keep _ (by decide)).trans invReg) hmu hsu hiu invSep mulSep huX hhist part
  refine ⟨t,_,.seq hu ht,by omega,?_,hres⟩
  intro a h₀ h₁ h₂
  exact (hframe a h₀ h₁ h₂).trans (hf a h₀)

end WMI.TensorPrune.SelectCopy
