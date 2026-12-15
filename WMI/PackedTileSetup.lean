import WMI.PackedTileLoop
import WMI.PivotCapacity

/-! Obtain the charged tiling geometry from a real multiplication
invocation. No tile sizes or floor square roots are supplied by the caller.
The three complete dimensions are pinned above the inner kernel registers. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Rows WMI.Packed.Walk
open WMI.PivotCache.Bank (limitCode limit_exec limit_saves)
variable {b p k w : ℕ} {s t : State b}

def initial : List Op :=
  [.mov 240 127,.mov 241 128,.mov 242 129,.lit 214 0,.mov 215 127,.alu .lt 234 127 129]
def minChoice : Cmd := .branch 234 (.op (.mov 234 240)) (.op (.mov 234 242))
def capacityTail : List Op :=
  [.lit 238 1,.alu .sub 227 235 238,.mov 217 234,.mov 222 234]
def runtime : Cmd :=
  .seq (block initial) (.seq minChoice (.seq limitCode (block capacityTail)))

structure Runtime (s : State b) (p k w : ℕ) : Prop where
  rows : s.reg 240=word b p
  inner : s.reg 241=word b k
  cols : s.reg 242=word b w
  outer : rowAxis.Cursor s 0 p (cap p w)
  colCap : s.reg 222=word b (cap p w)
  depthCap : s.reg 227=word b (depth (cap p w))

theorem runtime_exec (rows : s.reg 127=word b p) (cols : s.reg 129=word b w)
    (inner : s.reg 128=word b k) (hp : p<2^b) (hw : w<2^b)
    (fit : (cap p w+1)*(cap p w+1)<2^b) :
    ∃ t j, Exec runtime s j t ∧ j≤18+6*depth (cap p w) ∧
      Runtime t p k w ∧ t.mem=s.mem := by
  let u := cap p w
  let a := execute initial s
  have sign : a.reg 234=word b (if p<w then 1 else 0) := by
    change Bin.eval .lt (s.reg 127) (s.reg 129)=_
    rw [rows,cols,Bin.eval,word_exact hp,word_exact hw]
  have hi : 1<2^b := by
    change (u+1)*(u+1)<2^b at fit
    have lt : 0<(u+1)*(u+1) := by positivity
    exact (Nat.succ_le_of_lt lt).trans_lt fit
  have pick : ∃ v j, Exec minChoice a j v ∧ j≤3 ∧
      v.reg 234=word b u ∧ v.mem=s.mem ∧ (∀ z, z≠234→v.reg z=a.reg z) := by
    by_cases h : p<w
    · have nz : a.reg 234≠word b 0 := by rw [sign,ite_eq_left h];exact wNonzero hi (by decide)
      refine ⟨a.put 234 (a.reg 240),3,.yes nz .op,le_rfl,?_,rfl,fun z hz=>State.put_ne _ _ hz⟩
      rw [State.put_eq,show a.reg 240=s.reg 127 from rfl,rows,show u=p by exact min_eq_left h.le]
    · have hz : a.reg 234=word b 0 := by rw [sign,ite_eq_right h]
      refine ⟨a.put 234 (a.reg 242),2,.no hz .op,by decide,?_,rfl,fun z hz=>State.put_ne _ _ hz⟩
      rw [State.put_eq,show a.reg 242=s.reg 129 from rfl,cols,show u=w by exact min_eq_right (by omega)]
  obtain ⟨v,j,J,Jk,vu,vm,vr⟩ := pick
  obtain ⟨z,Z,rt,zm⟩ := limit_exec vu fit
  let t := execute capacityTail z
  have frame (i : Reg) (lo : i.val < 235 ∨ 238 < i.val) : z.reg i=v.reg i :=
    saved Z _ (limit_saves _ lo)
  have u' : z.reg 234=word b u := (frame 234 (by decide)).trans vu
  have count : z.reg 215=word b p :=
    (frame 215 (by decide)).trans ((vr _ (by decide)).trans rows)
  have offset : z.reg 214=word b 0 :=
    (frame 214 (by decide)).trans ((vr _ (by decide)).trans rfl)
  have dep : t.reg 227=word b (depth u) := by
    change Bin.eval .sub (z.reg 235) (word b 1)=_
    rw [rt]
    unfold WMI.Cost.blockSize depth
    have h := Nat.sqrt_le_self u
    have fu : u+1<2^b := (Nat.le_mul_of_pos_right _ (Nat.succ_pos u)).trans_lt fit
    rw [wSub (by omega) (by omega),Nat.add_sub_cancel]
  have go : Exec runtime s _ t := .seq (block_exec _ _) (.seq J (.seq Z (block_exec _ _)))
  refine ⟨t,_,go,?_,⟨?_,?_,?_,⟨offset,count,u'⟩,u',dep⟩,zm.trans vm⟩
  · change 6+(j+(5+6*u.sqrt+4))≤18+6*u.sqrt
    omega
  · exact (frame 240 (by decide)).trans ((vr 240 (by decide)).trans rows)
  · exact (frame 241 (by decide)).trans ((vr 241 (by decide)).trans inner)
  · exact (frame 242 (by decide)).trans ((vr 242 (by decide)).trans cols)

end WMI.Packed.Tile
