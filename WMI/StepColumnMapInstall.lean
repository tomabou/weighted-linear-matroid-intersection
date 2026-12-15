import WMI.StepColumnRelative

/-! Native plan commit: produce the new-relative-old indices first, then
overwrite the old permanent inverse map with the new fixed association.
No old map is read after the second call. -/
namespace WMI.StepTranspose.ColumnRelative
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache
variable {b m p u n : ℕ} {s : State b} {old new : Fin n ≃ Fin n}

def installBoot : List Op := [.mov 95 244,.mov 97 241,.mov 99 243]
def installCode : Cmd := .seq code (.seq (block installBoot) Position.init)
def installTicks (n : ℕ) := ticks n+6+8*n

theorem stable (j : Reg) (lo : 210<j.val) : Rows.saves j code=true := by
  have ne (x : Reg) (h : x.val≤210) : j≠x := by intro E;subst x;omega
  simp [code,setup,block,Rows.saves,Rows.silent,IndexCopy.saves j (Or.inr (by omega))
    (ne 206 (by decide)) (ne 208 (by decide)) (ne 209 (by decide)) (ne 210 (by decide)),
    ne 185 (by decide),ne 186 (by decide),ne 205 (by decide),ne 207 (by decide),
    ne 208 (by decide),ne 206 (by decide),ne 209 (by decide)]

theorem install (A : Args s m p u n) (R : Room b m p u n)
    (G : Position.Room b p m n)
    (O : Position.Image s m old) (N : Position.Forward s p new) :
    ∃ t, Exec installCode s (installTicks n) t ∧ Position.Image t m new ∧
      Position.Forward t p new ∧ IndexCopy.Index t u n (PriorityRows.ids (perm old new)) ∧
      ∀ a : Word b, (a.val<u ∨ u+n≤a.val) → (a.val<m ∨ m+n≤a.val) → t.mem a=s.mem a := by
  obtain ⟨v,ev,_,rv,fr⟩ := exec A R O N
  let w := execute installBoot v
  have pins (j : Reg) (hj : 210<j.val) := Rows.saved ev j (stable j hj)
  have nv : Position.Forward w p new := by
    intro j
    have hj := j.isLt
    change v.mem (word b (p+j.val))=_
    rw [fr _ (Or.inl (by rw [word_exact (by have := G.sourceFit;omega)];have := R.forward;omega))]
    exact N j
  obtain ⟨t,et,inv,fwd,ft⟩ := Position.make_inverse
    (s:=w) ((pins 244 (by decide)).trans A.forward)
      ((pins 243 (by decide)).trans A.inverse) ((pins 241 (by decide)).trans A.count) G nv
  refine ⟨t,?_,inv,fwd,?_,fun a ra ma => (ft a ma).trans (fr a ra)⟩
  · rw [show installTicks n=ticks n+(installBoot.length+(3+8*n)) by
      simp only [installTicks,installBoot,List.length_cons,List.length_nil];omega]
    exact .seq ev (.seq (block_exec _ _) et)
  · intro j hj
    rw [ft _ (Or.inr (by rw [word_exact (by have := R.finish;omega)];have := R.old;omega))]
    exact rv j hj

end WMI.StepTranspose.ColumnRelative
