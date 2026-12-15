import WMI.StepTransposePlanes
import WMI.PivotMirrorBoot

/-! Install a new Step's already packed baseline as the active resident
dictionary. There is no scalar initialization or lane unpacking. Only
the fixed field ROM is written by this entry; all other words, including
the new baseline, order tapes, and inverse position maps are untouched. -/
namespace WMI.PivotCache.StepActivate
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.FlushBoot
open WMI.StepTranspose

variable {F : Type} [Field F] {b q r n H u : ℕ} {e : F ≃ Fin q}
  {s t : State b} {C : Cache F r n}

abbrev geom (b u q r n H : ℕ) := Mirror.layout b u q r n (2^H)

def count : List Op :=
  [.alu .add 202 13 17,.alu .sub 202 202 16,.alu .shr 202 202 18,.alu .mul 142 202 14]

def anchors (q : ℕ) : Cmd := .seq (block (Start.before q)) (.seq (block count) (block (Start.after q)))
def code (e : F ≃ Fin q) : Cmd :=
  .seq (anchors q) (.seq (block (Mirror.locate q)) (FieldInit.code e))

structure Args (s : State b) (u r n H : ℕ) : Prop where
  head : s.reg 12=word b (Mirror.head u r)
  cols : s.reg 13=word b n
  rows : s.reg 15=word b r
  lanes : s.reg 17=word b (2^H)
  depth : s.reg 18=word b H

theorem packet_counts (A : Args s u r n H) (hL : 2^H≤b) (nfit : n+2^H<2^b) :
    let v := execute count (execute (Start.before q) s)
    v.reg 202=word b (Rows.parts n (2^H)) ∧ v.reg 142=word b (Rows.stride n q (2^H)) := by
  intro v
  have hh : H<b := Nat.lt_two_pow_self.trans_le hL
  have hh' : H<2^b := hh.trans Nat.lt_two_pow_self
  have nf : n+2^H-1<2^b := by omega
  have no : 1≤n+2^H := (Nat.two_pow_pos H).trans_le (Nat.le_add_left _ _)
  have h : v.reg 202=word b (Rows.parts n (2^H)) := by
    change Bin.eval .shr (Bin.eval .sub (Bin.eval .add (s.reg 13) (s.reg 17)) (word b 1)) (s.reg 18) = _
    rw [A.cols,A.lanes,A.depth,wAdd,wSub nfit no]
    change (if (word b H).val < b then word b ((word b (n+2^H-1)).val >>> (word b H).val) else word b 0) = _
    rw [word_exact hh',word_exact nf,ite_eq_left hh,Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨h,?_⟩
  change Bin.eval .mul (v.reg 202) (word b q) = _
  rw [h,wMul]
  rfl

theorem load_anchors (A : Args s u r n H) (hL : 2^H≤b) (nfit : n+2^H<2^b) :
    let v := execute (Start.after q) (execute count (execute (Start.before q) s))
    Exec (anchors q) s 27 v ∧ Anchors v (geom b u q r n H) r (Rows.parts n (2^H)) ∧
      v.reg 85=word b 0 ∧ v.mem=s.mem := by
  let x := execute (Start.before q) s
  let y := execute count x
  intro v
  have B : Start.Args s (s.reg 11).val (Mirror.head u r) r n (2^H) :=
    ⟨(word_round _).symm,A.head,A.cols,A.rows,A.lanes⟩
  have h := (Start.args B q).2
  have ⟨k,hstride⟩ := packet_counts (q:=q) A hL nfit
  have hs : v.reg 214 = word b (Start.scratch (Mirror.head u r) q r n (2^H)) := by
    change Bin.eval .add (x.reg 212) (Bin.eval .mul (x.reg 220) (y.reg 142)) = _
    rw [h.dst,h.cap,hstride,wMul,wAdd]
    rfl
  refine ⟨.seq (block_exec _ _) (.seq (block_exec _ _) (block_exec _ _)),⟨?_,
    h.first,h.left_stride,h.right,hstride,h.dst,h.rows,hs,hstride,k⟩,rfl,rfl⟩
  change Bin.eval .add (v.reg 214) (Bin.eval .add (word b (3*q+3*q*q))
    (Bin.eval .mul (x.reg 220) (word b 4))) = _
  rw [hs,h.cap,wMul,wAdd,wAdd]
  rfl

theorem resident (A : Args s u r n H) (hr : 0<r) (hL : 2^H≤b) (nfit : n+2^H<2^b)
    (fit : Start.offset (Mirror.head u r) q r n (2^H)<2^b) (empty : C.history.length=0)
    (B : Planes.FieldImage e s (geom b u q r n H).addr H r n hL C.base) :
    ∃ t, Exec (anchors q) s 27 t ∧ t.mem=s.mem ∧
      Resident e C t (Nat.two_pow_pos H) hL (geom b u q r n H) := by
  let v := execute (Start.after q) (execute count (execute (Start.before q) s))
  obtain ⟨run,A',k,mem⟩ := load_anchors A hL nfit
  refine ⟨v,run,mem,⟨A',by rw [empty]; exact k,Start.room hr (Nat.two_pow_pos H) fit (by omega),?_,?_⟩⟩
  · intro i j
    have old := B i j
    simp only [Nat.not_lt_zero,ite_false]
    change Enc (Image.codec e) s
      (word b ((geom b u q r n H).addr+i.val*(geom b u q r n H).ds+j.val/(2^H)*q))
      (PlaneFlush.lane j (Nat.two_pow_pos H) hL) (C.base i j)
    have eq : Rect.slot b (geom b u q r n H).addr q (Planes.Z n H) i.val (j.val/(2^H)) =
        word b ((geom b u q r n H).addr+i.val*(geom b u q r n H).ds+j.val/(2^H)*q) := by
      unfold Rect.slot geom Mirror.layout Start.geometry Rows.stride
      congr 1
      ring
    rw [← eq]
    exact old
  · constructor
    · intro _ j; exact Fin.elim0 (Fin.cast empty j)
    · intro j; exact Fin.elim0 (Fin.cast empty j)

theorem ready (A : Args s u r n H) (hr : 0<r) (hL : 2^H≤b) (nfit : n+2^H<2^b)
    (fit : Start.offset (Mirror.head u r) q r n (2^H)<2^b) (empty : C.history.length=0)
    (B : Planes.FieldImage e s (geom b u q r n H).addr H r n hL C.base) :
    ∃ t, Exec (code e) s (33+4*FieldInit.span q) t ∧
      Load.Outside s t (Mirror.table u q r n (2^H)) (FieldInit.span q) ∧
      Mirror.Ready e C t (Nat.two_pow_pos H) hL u := by
  obtain ⟨v,ar,mem,rv⟩ := resident A hr hL nfit fit empty B
  obtain ⟨t,run,frame,ready⟩ := Mirror.install rv fit empty
  refine ⟨t,?_,fun x hx => (frame x hx).trans (congrFun mem x),ready⟩
  rw [show 33+4*FieldInit.span q=27+(6+4*FieldInit.span q) by omega]
  exact .seq ar run

end WMI.PivotCache.StepActivate
