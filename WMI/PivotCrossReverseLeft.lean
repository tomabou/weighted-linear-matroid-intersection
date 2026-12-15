import WMI.PivotCrossPreparedComplete
import WMI.PivotReverseGather
import WMI.PivotCrossTransposeCache

/-! Boot the numerical A operand of a reverse cut from actual V planes. -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q n r rows p L off lease scratch dst up lp ls rp rs zp zs rowList terms vp vs rd : ℕ}
  {s : State b} {e : F ≃ Fin q} {D : Cache F rows ((p+1)*L)}
  {ids : ℕ→ℕ} {f : ℕ→ℕ→F}

structure ReversePort (s : State b) (vp vs rd : ℕ) : Prop where
  input : s.reg 176=word b vp
  stride : s.reg 177=word b vs
  coordinates : s.reg 181=word b rd

def reverseSetup (q : ℕ) : List Op :=
  [.mov 169 176,.mov 170 177,.mov 168 181,.mov 167 223,.mov 151 230,
    .mov 166 224,.mov 171 85,.lit 172 q,.lit 173 1]

def reverseLeft (q : ℕ) := Cmd.seq (block (reverseSetup q)) ReverseGather.code

def reverseLeftTicks (q rows k : ℕ) := 9+ReverseGather.ticks q rows k

theorem reverseLeft_saves (q : ℕ) (z : Reg) (h : z.val<150 ∨ 175<z.val) :
    Rows.saves z (reverseLeft q)=true := by
  have ne (r : Reg) (hr : 150≤r.val ∧ r.val≤175) : z≠r := by intro eq; subst z; omega
  simp [reverseLeft,reverseSetup,block,Rows.saves,Rows.silent,ReverseGather.saves z h,
    ne 169 (by decide),ne 170 (by decide),ne 168 (by decide),ne 167 (by decide),
    ne 151 (by decide),ne 166 (by decide),ne 171 (by decide),ne 172 (by decide),ne 173 (by decide)]

omit [Field F] in
theorem reverseLeft_exec
    (P : Plan s rows D.history.length (p+1) L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (A : ReversePort s vp vs rd)
    (room : ReverseGather.Room b q n L vp vs rd rowList lease rows D.history.length ids)
    (hL : 0<L) (hb : L≤b) (fit : lease<2^b)
    (I : IndexCopy.Index s rowList rows ids) (Y : Slice.Coordinate s rd n L 0)
    (V : ReverseGather.VImage e s n L vp vs D.history.length hL hb f)
    (logical : ∀ (a : Fin rows) (k : Fin D.history.length), f (ids a.val) k.val=D.left a k) :
    ∃ t, Exec (reverseLeft q) s (reverseLeftTicks q rows D.history.length) t ∧
      (∀ z : Reg, (PlanReg z ∨ z=221 ∨ (211≤z.val ∧ z.val<236)) → t.reg z=s.reg z) ∧
      Gather.Outside s t lease (rows*D.history.length*q) ∧
      ∀ lane : Fin b, lane.val<L → Call.InMatrix e t (word b lease) lane 0 D.left := by
  let u := execute (reverseSetup q) s
  have G : ReverseGather.Args u q vp vs rd rowList lease rows D.history.length :=
    ⟨A.input,A.stride,A.coordinates,P.rowList,P.lease,P.rows,P.history,rfl,rfl⟩
  obtain ⟨t,run,fr,dat⟩ := ReverseGather.exec G room hL hb I Y V
  have ex : Exec (reverseLeft q) s (reverseLeftTicks q rows D.history.length) t :=
    .seq (block_exec _ _) run
  refine ⟨t,ex,?_,?_,?_⟩
  · intro z hz
    apply Rows.saved ex z (reverseLeft_saves q z ?_)
    rcases hz with hz|hz|hz
    · have h := plan_range z hz
      omega
    · subst z; decide
    · omega
  · intro a ha
    change a.val<lease ∨ lease+rows*D.history.length*q≤a.val at ha
    exact fr a (by simpa only [Nat.mul_assoc] using ha)
  · intro lane _ i j
    have H := dat i.val i.isLt j.val j.isLt lane
    change Enc (Image.codec e) t _ lane (f (ids i.val) j.val) at H
    rw [logical i j] at H
    rw [word_exact fit,Nat.zero_mul,Nat.add_zero]
    exact H

end WMI.PivotCache.CrossBlock
