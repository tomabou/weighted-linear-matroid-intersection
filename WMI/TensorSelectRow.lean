import WMI.TensorElimCommitBridge
import Mathlib.Data.List.FinRange

/-! Execute one actual greedy independent-row selection step. The candidate
row is a mutable scratch copy. The existing normalized history remains
read-only, and an independent row appends exactly one history record. -/
namespace WMI.TensorPrune.SelectRow

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Eliminate

variable {F : Type} [Field F] [DecidableEq F] {b q d : ℕ}

def program (e : F ≃ Fin q) : Cmd := .seq ElimSweep.command (ElimCommit.appendProgram e)

theorem choose_zero (x : Vec F d) (hx : x=0) : choose x = none := by
  subst x
  apply List.find?_eq_none.mpr
  simp

theorem choose_first (x : Vec F d) (i : Fin d) (hn : x i ≠ 0)
    (hz : ∀ j : Fin d, j.val < i.val → x j=0) : choose x = some i := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hn,i.val,by simp,by simp,?_⟩
  intro j hj
  have hJ : j<d := hj.trans i.isLt
  simpa [show (List.finRange d)[j]'(by simp [hJ]) = (⟨j,hJ⟩ : Fin d) by simp] using hz ⟨j,hJ⟩ hj

theorem sweep_saves (z : Reg) (hz : 187<z.val) :
    Rows.saves z ElimSweep.command = true := by
  have ne (a : Reg) (ha : a.val ≤ 187) : z ≠ a := fun e => by rw [e] at hz; omega
  simp [ElimSweep.command,ElimSweep.setup,ElimSweep.bump,block,Rows.saves,Rows.silent,
    ElimSweep.row_saved z (Or.inr (Or.inr (by omega))),ne 170 (by decide),ne 171 (by decide),
    ne 172 (by decide),ne 173 (by decide),ne 182 (by decide),ne 183 (by decide),
    ne 184 (by decide),ne 187 (by decide)]

-- The frame for a whole step is the union of candidate and one fresh record.
def Frame (s t : State b) (x p i d : ℕ) : Prop :=
  ∀ z : Word b, (z.val<x ∨ x+d≤z.val) →
    (z.val<p ∨ p+d≤z.val) → z.val≠i → t.mem z=s.mem z

theorem exec (e : F ≃ Fin q) {s : State b} {x p i times minus inv : ℕ}
    (ps : List (Pivot F d)) (X : Vec F d)
    (h : ElimSweep.Args (q:=q) (d:=d) s x p i ps.length times minus)
    (sweepRoom : ElimSweep.Room b q d x p i ps.length times minus)
    (commitRoom : ElimCommit.Room b q x (p+ps.length*d) (i+ps.length) d times inv)
    (invReg : s.reg 188=word b inv)
    (hm : Table e (·*·) s times) (hs : Table e (·-·) s minus)
    (hIv : WMI.PivotCache.Append.Inverses e s inv)
    (invSep : x+d ≤ inv ∨ inv+q≤x)
    (mulSep : x+d≤times ∨ times+q*q≤x)
    (hx : Cells e s x (List.ofFn X)) (hp : ElimSweep.History e s p i ps)
    (part : p+(ps.length+1)*d ≤ i ∨ i+ps.length+1≤p) :
    ∃ t k, Exec (program e) s k t ∧ k ≤ ElimSweep.ticks d ps.length+20*d+23 ∧
      Frame s t x (p+ps.length*d) (i+ps.length) d ∧
      ((choose (reduce ps X)=none ∧ t.reg 74=word b 0 ∧ ElimSweep.History e t p i ps) ∨
      ∃ j : Fin d, choose (reduce ps X)=some j ∧ t.reg 74=word b 1 ∧ t.reg 72=word b j.val ∧
        ElimSweep.History e t p i (Eliminate.append ps X j)) := by
  obtain ⟨u,hu,huf,hargs,hX⟩ := ElimSweep.exec e ps X h sweepRoom hm hs hx hp
  have hIn : u.reg 188=word b inv := (Rows.saved hu _ (sweep_saves _ (by decide))).trans invReg
  have hI : WMI.PivotCache.Append.Inverses e u inv := by
    intro z
    rw [huf _]
    · exact hIv z
    · have hz := (e z).isLt
      have hif := commitRoom.invFit
      rw [word_exact (by omega)]
      omega
  have hMu := ElimRAM.preserves_table e (·*·) commitRoom.mulFit mulSep huf hm
  have hH := ElimSweep.keep_history e hp sweepRoom.rowsFit sweepRoom.idsFit sweepRoom.rowSep sweepRoom.idxSep huf
  obtain ⟨t,k,ht,hk,htf,hout⟩ := ElimCommit.append_from_sweep e ps X hargs hIn commitRoom hX hMu hI hH part
  refine ⟨t,_,.seq hu ht,by omega,?_,?_⟩
  · intro z hx' hp' hi'
    exact (htf z hp' (by omega)).trans (huf z hx')
  · rcases hout with ⟨hz,hflag,hmem⟩ | ⟨j,hn,hzs,hflag,hj,hist⟩
    · left
      exact ⟨choose_zero _ hz,hflag,ElimSweep.keep_history e hH sweepRoom.rowsFit sweepRoom.idsFit sweepRoom.rowSep sweepRoom.idxSep (fun z _ => congrFun hmem z)⟩
    · right
      exact ⟨j,choose_first _ j hn hzs,hflag,hj,hist⟩

end WMI.TensorPrune.SelectRow
