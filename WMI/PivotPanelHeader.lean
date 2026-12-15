import WMI.PivotGatherReady
import WMI.PivotPanelWalk

/-!
# Re-entrant header for the packed flush panel call

The previous panel may clobber every low register used by the matrix
product or gather. The caller's persistent registers (including the
panel walk and the packed source geometry) are copied or used as inputs,
never overwritten by the header. Thus each panel starts independently
of any of the preceding panel's scratch state.
-/
namespace WMI.PivotCache.PanelHeader

open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b pL sL pR sR scale k dst rows scratch ds first cols : Nat}
variable {s : State b} {off : Word b}

structure Persistent (s : State b) (off : Word b) (pL sL pR sR scale k dst rows scratch ds : Nat) : Prop where
  offset : s.reg 255 = off
  left : s.reg 216 = word b pL
  left_stride : s.reg 217 = word b sL
  right : s.reg 218 = word b pR
  right_stride : s.reg 219 = word b sR
  scale : s.reg 220 = word b scale
  active : s.reg 221 = word b k
  dest : s.reg 212 = word b dst
  rows : s.reg 213 = word b rows
  scratch : s.reg 214 = word b scratch
  dst_stride : s.reg 215 = word b ds

def ops : List Op :=
  [.mov 180 216,.mov 182 217,.mov 191 218,.mov 193 219,
   .mov 120 220,.mov 128 221,.mov 127 213,.mov 129 208,
   .lit 124 0,.alu .mul 125 213 221,.alu .mul 132 221 208,.alu .add 50 125 132]

def code : Cmd := block ops

def bank (rows k cols : Nat) := rows*k+k*cols

theorem saves (z : Reg) (h : 199 ≤ z.val) : Rows.saves z code = true := by
  have neq (w : Reg) (hw : w.val < 199) : z ≠ w := by intro he; subst z; omega
  simp [code,ops,block,Rows.saves,Rows.silent,neq 180 (by decide),neq 182 (by decide),
    neq 191 (by decide),neq 193 (by decide),neq 120 (by decide),neq 128 (by decide),
    neq 127 (by decide),neq 129 (by decide),neq 124 (by decide),neq 125 (by decide),
    neq 132 (by decide),neq 50 (by decide)]

theorem Persistent.transfer {t : State b}
    (h : Persistent s off pL sL pR sR scale k dst rows scratch ds)
    (reg : ∀ i : Reg, 199 ≤ i.val → t.reg i = s.reg i) :
    Persistent t off pL sL pR sR scale k dst rows scratch ds := by
  constructor
  all_goals
    rw [reg _ (by decide)]
    first | exact h.offset | exact h.left | exact h.left_stride | exact h.right | exact h.right_stride |
      exact h.scale | exact h.active | exact h.dest | exact h.rows | exact h.scratch | exact h.dst_stride

theorem exec (H : Persistent s off pL sL pR sR scale k dst rows scratch ds)
    (path : s.reg 205 = word b first) (count : s.reg 208 = word b cols) :
    let t := execute ops s
    Exec code s 12 t ∧ Call.Args t off (bank rows k cols) scale 0 (rows*k) rows k cols ∧
      GatherReady.Params t pL sL pR sR first dst ds scratch rows cols ∧ t.mem = s.mem ∧
      (∀ i : Reg, 199 ≤ i.val → t.reg i = s.reg i) := by
  intro t
  have run : Exec code s 12 t := block_exec ops _
  have hY : t.reg 125 = word b (rows*k) := by
    change Bin.eval .mul (s.reg 213) (s.reg 221) = _
    rw [H.rows,H.active,wMul]
  have hW : t.reg 132 = word b (k*cols) := by
    change Bin.eval .mul (s.reg 221) (s.reg 208) = _
    rw [H.active,count,wMul]
  have hb : t.reg 50 = word b (bank rows k cols) := by
    change Bin.eval .add (t.reg 125) (t.reg 132) = _
    rw [hY,hW,wAdd]; rfl
  exact ⟨run,⟨H.offset,hb,H.scale,rfl,hY,H.rows,H.active,count⟩,
    ⟨H.left,H.left_stride,H.right,H.right_stride,path,H.dest,H.dst_stride,H.scratch,H.rows,count⟩,
    rfl,fun z hz => Rows.saved run z (saves z hz)⟩

theorem picked {done rem width : Nat} (H : Persistent s off pL sL pR sR scale k dst rows scratch ds)
    (h : PanelWalk.Picked s done rem width) :
    let t := execute ops s
    Exec code s 12 t ∧
      Call.Args t off (bank rows k (min rem width)) scale 0 (rows*k) rows k (min rem width) ∧
      GatherReady.Params t pL sL pR sR done dst ds scratch rows (min rem width) ∧
      t.mem = s.mem ∧ Persistent t off pL sL pR sR scale k dst rows scratch ds ∧
      PanelWalk.Picked t done rem width := by
  obtain ⟨run,args,params,mem,regs⟩ := exec H h.cur.pos h.selected
  refine ⟨run,args,params,mem,H.transfer regs,?_⟩
  apply h.frame run
  exact ⟨saves 205 (by decide),saves 206 (by decide),saves 207 (by decide),saves 208 (by decide),saves 209 (by decide)⟩

end WMI.PivotCache.PanelHeader
