import WMI.PivotCrossComplete

/-! # Caller save for the crossing block ABI -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed
variable {F : Type} [Field F] {b q : ℕ} {e : F ≃ Fin q}
  {s t : State b} {inner : Cmd}

theorem stripe_high (z : Reg) (hz : 210<z.val) : Rows.saves z (stripeOutput q)=true := by
  have ne (x : Reg) (hx : x.val≤206) : z≠x := by intro eq;subst x;omega
  simp [stripeOutput,stripeBoot,block,Rows.saves,Rows.silent,
    IndexCopy.rect_saves z (Or.inr (Or.inr hz)),
    ne 185 (by decide),ne 186 (by decide),ne 199 (by decide),ne 200 (by decide),
    ne 201 (by decide),ne 202 (by decide),ne 203 (by decide),ne 204 (by decide),
    ne 205 (by decide),ne 206 (by decide)]

theorem complete_high (H : PanelKernel.High inner)
    (z : Reg) (hz : 210<z.val) (h₀ : z≠254) (h₁ : z≠255) :
    Rows.saves z (complete e inner)=true := by
  simp [complete,Rows.saves,command_high H z hz h₀ h₁,stripe_high z hz]

def callerMap : List (Reg × Reg) :=
  [(24,236),(28,237),(34,238),(35,239),(87,240),(88,241),(89,242),(90,243),
    (91,244),(92,245),(141,246),(163,247),(165,248),(170,249),(178,250),(179,211)]

def saveCaller := callerMap.map (fun p => Op.mov p.2 p.1)
def restoreCaller := callerMap.map (fun p => Op.mov p.1 p.2)

theorem saved_mem (s : State b) : (execute saveCaller s).mem=s.mem := rfl
theorem restored_mem (s : State b) : (execute restoreCaller s).mem=s.mem := rfl

private theorem saved_pair (x y : Reg) (h : (x,y)∈callerMap) :
    (execute saveCaller s).reg y=s.reg x := by
  simp only [callerMap,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> rfl

private theorem restored_pair (x y : Reg) (h : (x,y)∈callerMap) :
    (execute restoreCaller s).reg x=s.reg y := by
  simp only [callerMap,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> rfl

private theorem pair_safe (x y : Reg) (h : (x,y)∈callerMap) :
    210<y.val ∧ y≠254 ∧ y≠255 := by
  simp only [callerMap,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> decide

def saveComplete (e : F ≃ Fin q) (inner : Cmd) : Cmd :=
  .seq (block saveCaller) (.seq (complete e inner) (block restoreCaller))

theorem caller_exec {ticks : ℕ} (H : PanelKernel.High inner)
    (go : Exec (complete e inner) (execute saveCaller s) ticks t) :
    let u := execute restoreCaller t
    Exec (saveComplete e inner) s (16+(ticks+16)) u ∧
      u.mem=t.mem ∧
      ∀ x y : Reg, (x,y)∈callerMap → u.reg x=s.reg x := by
  refine ⟨.seq (block_exec _ _) (.seq go (block_exec _ _)),rfl,?_⟩
  intro x y h
  obtain ⟨h1,h2,h3⟩ := pair_safe x y h
  rw [restored_pair _ _ h,Rows.saved go _ (complete_high H y h1 h2 h3),saved_pair _ _ h]

end WMI.PivotCache.CrossBlock

