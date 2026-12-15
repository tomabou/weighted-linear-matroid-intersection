import WMI.PivotFlush

/-!
# Counted cache policy at an exchange and at a Step boundary

The policy code and its charges are unconditional. An arbitrary supplied
flush command must satisfy the explicit refinement interface; this file
does not implement that command. In particular, plugging in `skip` is
not a proof of a subroutine that writes the new baseline.
-/
namespace WMI.PivotCache.Policy

open WMI.RAM WMI.PivotCache.Layout WMI.PivotCache.Sweep
variable {F : Type} [Field F] {b q r n : Nat} {e : F ≃ Fin q}
variable {L : Region} {C : Cache F r n} {i : Fin r} {j : Fin n} {s : State b}

/-- The caller supplies a *command*, not a unit-charge abstract action.
The bound is for the command's real counted execution. -/
def Flush (e : F ≃ Fin q) (L : Region) (r n : Nat) (f : Cmd) (charge : Nat) : Prop :=
  ∀ (s : State b) (C : Cache F r n) (i : Fin r) (j : Fin n),
    Image e s L C → Globals e s L C i j → 0 < C.history.length →
    ∃ t k, Exec f s k t ∧ k ≤ charge ∧
      Image e t L C.flush ∧ Globals e t L C.flush i j

def check : List Op := [.alu .eq 98 85 71]
def accept (f : Cmd) : Cmd := .seq Sweep.pivot (.seq (block check) (.branch 98 f .skip))
def stepEnd (f : Cmd) : Cmd := .branch 85 f .skip

private theorem test (g : Globals e s L C i j) (hf : C.history.length < 2^b)
    (hc : L.cap < 2^b) (h1 : 1 < 2^b) :
    let t := execute check s
    (t.reg 98 = word b 0 ↔ C.history.length ≠ L.cap) ∧
    Globals e t L C i j ∧ t.mem = s.mem := by
  intro t
  refine ⟨?_,⟨g.cap,g.cols,g.ubase,g.vbase,g.base,g.pivot,g.invPtr,g.sub,g.zero,g.one,
    g.active,g.litone,g.qsize,g.mul,g.enter,g.add,g.rows⟩,rfl⟩
  · change Bin.eval .eq (s.reg 85) (s.reg 71) = word b 0 ↔ _
    rw [g.active,g.cap,Bin.eval,word_exact hf,word_exact hc]
    have hn := addr_diff h1 (by omega : 0 < 2^b) (by decide : 1 ≠ 0)
    split <;> simp_all

private theorem empty_eq (h : C.history.length = 0) : C.flush = C := by
  cases C with
  | mk A xs =>
    have he : xs = [] := List.length_eq_zero_iff.mp h
    subst xs
    change ({ base := A + (Cache.mk A []).left * (Cache.mk A []).right, history := [] } : Cache F r n) = ⟨A,[]⟩
    congr 1
    ext i j
    simp [Cache.left,Cache.right,Matrix.add_apply]

theorem add_exchange {f : Cmd} {cost : Nat} (flush : Flush (b := b) e L r n f cost)
    (g : Globals e s L C i j) (h : Image e s L C)
    (hr : r < 2^b) (hn : n < 2^b) (hcap : L.cap < 2^b)
    (room : C.history.length < L.cap) :
    ∃ t k, Exec (accept f) s k t ∧
      Image e t L (C.insert L.cap i j) ∧ Globals e t L (C.insert L.cap i j) i j ∧
      k ≤ clocks r n C.history.length + 3 + (if C.history.length+1 = L.cap then cost else 0) := by
  obtain ⟨u, pivot, hu, gu, _⟩ := pivot_exec g h hr hn room
  let D := C.push (C.prepare i j)
  have hlen : D.history.length = C.history.length+1 := by simp [D,Cache.push]
  let v := execute check u
  obtain ⟨flag,gv,mem⟩ := test gu (by rw [hlen]; omega) hcap h.bound.one
  have hv := hu.congr mem.symm
  by_cases hh : C.history.length+1 = L.cap
  · have hat : v.reg 98 ≠ word b 0 := by
      intro ht
      exact flag.mp ht (by rw [hlen,hh])
    have hC : C.insert L.cap i j = D.flush := by
      dsimp only [Cache.insert,D]
      rw [ite_eq_left (by change L.cap ≤ D.history.length; rw [hlen,hh])]
    obtain ⟨t,k,run,hk,hout,gg⟩ := flush v D i j hv gv (by omega)
    refine ⟨t, _, .seq pivot (.seq (block_exec check _) (.yes hat run)), ?_, ?_, ?_⟩
    · rwa [hC]
    · rwa [hC]
    · rw [ite_eq_left hh]; have hc : check.length = 1 := rfl; omega
  · have hat : v.reg 98 = word b 0 := flag.mpr (by rwa [hlen])
    have hC : C.insert L.cap i j = D := by
      dsimp only [Cache.insert,D]
      rw [ite_eq_right (by change ¬ L.cap ≤ D.history.length; omega)]
    refine ⟨v, _, .seq pivot (.seq (block_exec check _) (.no hat .skip)), ?_, ?_, ?_⟩
    · rwa [hC]
    · rwa [hC]
    · rw [ite_eq_right hh]; have hc : check.length = 1 := rfl; omega

theorem finish_step {f : Cmd} {cost : Nat} (flush : Flush (b := b) e L r n f cost)
    (g : Globals e s L C i j) (h : Image e s L C) (hcap : L.cap < 2^b) :
    ∃ t k, Exec (stepEnd f) s k t ∧
      Image e t L C.flush ∧ Globals e t L C.flush i j ∧
      k ≤ if C.history.length = 0 then 1 else cost+2 := by
  by_cases hz : C.history.length = 0
  · have hzero : s.reg 85 = word b 0 := g.active.trans (by rw [hz])
    rw [ite_eq_left hz,empty_eq hz]
    exact ⟨s,1,.no hzero .skip,h,g,le_rfl⟩
  · have hpos : 0 < C.history.length := by omega
    have hne : s.reg 85 ≠ word b 0 := by
      rw [g.active]
      have := h.room
      exact addr_diff (by omega) (by omega) hz
    obtain ⟨t,k,he,hl,ht,hg⟩ := flush s C i j h g hpos
    exact ⟨t,_,.yes hne he,ht,hg,by rw [ite_eq_right hz]; omega⟩

end WMI.PivotCache.Policy
