import WMI.TensorSchurTail

/-! Actual selected right operand from the stored minor row tape and
the native group cursor, including local tail sanitation. -/
namespace WMI.TensorPrune.SchurTile
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.ProfileDriver
open WMI.PivotCache.IndexCopy
variable {F : Type} [Field F] {b q n m : ℕ} {s : State b} {g : Layout}

def rightCode (e : F ≃ Fin q) :=
  Cmd.seq (SchurGather.groupCode q) (tailCode e)

theorem right_exec (e : F ≃ Fin q) {src rt ct dst start width valid : ℕ}
    {M : Matrix (Fin n) (Fin g.columns) F} (sel : Fin m → Fin n)
    {p : ℕ → ℕ} (hp : ∀ i : Fin m, p i.val=(sel i).val)
    (A : SchurGather.Args s src rt ct dst m start width (rowWords g q))
    (I : Index s rt m p)
    (R : RectRoom b q (src+start*q) rt ct (rowWords g q) q dst m width p id)
    (ctFit : ct+width≤2^b) (rtLo : rt+m≤ct)
    (srcLo : ∀ i<m, ∀ j<width, src+start*q+p i*rowWords g q+j*q+q≤ct)
    (P : PackedMat e s g src M) (C : Cut g start width valid g.lanes)
    (hV : s.reg 182=word b valid) (hL : s.reg 234=word b g.lanes)
    (hLn : 0<g.lanes) (hW : g.lanes≤b)
    (hr : dst+(width-1)*q+m*(width*q)≤2^b) :
    ∃ t, Exec (rightCode e) s
      (41+6*width+rectCost q m width+TailRows.ticks q m) t ∧
      (∀ a : Word b, (a.val<dst ∨ dst+m*(width*q)≤a.val) →
        (a.val<ct ∨ ct+width≤a.val) → t.mem a=s.mem a) ∧
      (∀ z : Reg, 160≤z.val → (z.val≤197 ∨ 220≤z.val ∧ z.val≤238) → t.reg z=s.reg z) ∧
      ∀ l : Fin b, l.val<g.lanes → Call.RowsAt e t l dst (width*q) (rhs M sel start width l) := by
  let u := execute SchurGather.saveGroup s
  have Au : SchurGather.Args u src rt ct dst m start width (rowWords g q) :=
    ⟨A.parent,A.rowTape,A.colTape,A.target,A.rows,A.group,A.width,A.stride⟩
  obtain ⟨t₀,h₀,_,fr₀,vals⟩ := SchurGather.exec Au
    (show Index u rt m p from I) R ctFit rtLo srcLo
  obtain ⟨v,hv,vm,keepGroup⟩ := SchurGather.protect_group q h₀
  have next (r : Reg) (h : r.val<183 ∨ 190<r.val ∧ r.val<198 ∨ 219<r.val) : v.reg r=s.reg r :=
    Rows.saved hv r (SchurGather.group_saves q h)
  have regs : ∀ z : Reg, 160≤z.val → (z.val≤197 ∨ 220≤z.val ∧ z.val≤238) → v.reg z=s.reg z := by
    intro r lo hi
    by_cases h₁ : r.val<183
    · exact next r (.inl h₁)
    by_cases h₂ : r.val≤190
    · exact keepGroup r (by omega) h₂
    exact next r (by omega)
  let w := execute (tailPrep q) v
  obtain ⟨arg,wm⟩ := prepare_tail (q:=q) ((next 117 (by decide)).trans A.target)
    ((next 181 (by decide)).trans A.width) ((next 182 (by decide)).trans hV)
    ((next 234 (by decide)).trans hL) ((next 163 (by decide)).trans A.rows) R.widthFit C.positive
  have V : ∀ (i : Fin m) (j : Fin width) z, z<q →
      w.mem (word b (dst+i.val*(width*q)+j.val*q+z))=
        s.mem (word b (src+(sel i).val*rowWords g q+(start+j.val)*q+z)) := by
    intro i j z hz
    rw [wm,vm,vals i.val i.isLt j.val j.isLt z hz,hp i]
    rfl
  obtain ⟨t,ht,fr,vals'⟩ := clean e sel P C V arg hW hLn
    (Nat.le_mul_of_pos_left _ C.positive) R.heightFit hr
  have hTail : Exec (tailCode e) v ((tailPrep q).length+TailRows.ticks q m) t :=
    .seq (block_exec _ _) ht
  refine ⟨t,?_,?_,?_,vals'⟩
  · have EE := Exec.seq hv hTail
    have len : (tailPrep q).length=9 := rfl
    have arithmetic : 8+(16+6*width+rectCost q m width)+8+
        ((tailPrep q).length+TailRows.ticks q m) =
      41+6*width+rectCost q m width+TailRows.ticks q m := by omega
    exact arithmetic ▸ EE
  · intro z ha hb
    exact (fr z ha).trans ((congrFun wm z).trans
      ((congrFun vm z).trans (fr₀ z ha hb)))
  · intro r lo hi
    exact (Rows.saved hTail r (tail_saves e (.inl (by omega)))).trans (regs r lo hi)

end WMI.TensorPrune.SchurTile
