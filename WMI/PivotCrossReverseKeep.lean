import WMI.PivotCrossReverseBase
import WMI.PivotPackedPrep

/-! # Simultaneous native and reverse cache images
A non-flushing pivot never refreshes the transposed baseline. Its new
packed Uᵀ row comes from the scalar mirror written by that pivot. -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n L raw scan ubase bbase : ℕ} {s t : State b}
  {e : F ≃ Fin q} {C : Cache F r n} {hL : 0<L} {hb : L≤b}

omit [Field F] in
theorem BaseTranspose.keep (I : BaseTranspose e C s bbase L hL hb)
    (fit : bbase+n*Rows.stride r q L≤2^b)
    (mem : ∀ x : Word b, bbase≤x.val → x.val<bbase+n*Rows.stride r q L → t.mem x=s.mem x) :
    BaseTranspose e C t bbase L hL hb := by
  intro i j
  have row := Nat.mul_le_mul_right (Rows.stride r q L) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at row
  have qPos : 0<q := Nat.zero_le (e (C.base j i)).val |>.trans_lt (e (C.base j i)).isLt
  have c := Rows.bit_address j.isLt (Nat.sub_lt qPos (by decide : 0<1)) hL
  apply PlaneTerm.enc_keep e (by omega) ?_ (I i j)
  intro a ha hb
  exact mem a (by omega) (by omega)

omit [Field F] in
theorem BaseTranspose.push (I : BaseTranspose e C s bbase L hL hb) (o : Outer F r n) :
    BaseTranspose e (C.push o) s bbase L hL hb := I

theorem reverseUpkeep (o : Outer F r n) (H : Mirror.Ready e (C.push o) s hL hb raw)
    (A : ReverseU.Args s raw scan ubase r L C.history.length q)
    (R : ReverseU.Room b q r L raw scan ubase C.history.length)
    (sep : Start.offset (Mirror.head raw r) q r n L≤scan)
    (highBase : ubase+(C.history.length+1)*Rows.stride r q L≤bbase)
    (baseFit : bbase+n*Rows.stride r q L≤2^b)
    (U : ReverseU.Image e C s ubase L hL hb) (B : BaseTranspose e C s bbase L hL hb) :
    ∃ t, Exec (ReverseU.code q) s (ReverseU.ticks q r L) t ∧
      Mirror.Ready e (C.push o) t hL hb raw ∧
      ReverseU.Image e (C.push o) t ubase L hL hb ∧
      BaseTranspose e (C.push o) t bbase L hL hb ∧
      ∀ x : Word b, (x.val<scan ∨ scan+r≤x.val) →
        (x.val<ubase+C.history.length*Rows.stride r q L ∨
          ubase+(C.history.length+1)*Rows.stride r q L≤x.val) → t.mem x=s.mem x := by
  obtain ⟨t,run,U',fr⟩ := ReverseU.append A R hL hb U o H.old
  have lo := R.order
  have mm (x : Word b) (hx : x.val<scan) : t.mem x=s.mem x :=
    fr x (Or.inl hx) (Or.inl (by omega))
  have active (z : Reg) (h : PackedPrep.geomReg z) : t.reg z=s.reg z := by
    unfold PackedPrep.geomReg at h
    apply Rows.saved run z (ReverseU.saves q z (by omega) (by omega))
  have count := (Rows.saved run 85 (ReverseU.saves q _ (by decide) (by decide))).trans H.packed.active
  have cap : (C.push o).history.length≤r+1 := by
    have := R.slot; simp only [Cache.push,List.length_append,List.length_singleton];omega
  have H' : Mirror.Ready e (C.push o) t hL hb raw := by
    apply MirrorFrame.keepCap H cap ?_ (PackedPrep.anchor_eq H.packed.anchors active) count
    intro a hA
    have room := H.packed.room
    have fR := room.rightFit
    have fD := room.dstFit
    have fS := room.scratchFit
    change Start.right (Mirror.head raw r) q r+(C.push o).history.length*Rows.stride n q L≤
      Start.address (Mirror.head raw r) q r n at fR
    change Start.address (Mirror.head raw r) q r n+Rows.stride n q L+r*Rows.stride n q L≤
      Start.scratch (Mirror.head raw r) q r n L at fD
    change Start.scratch (Mirror.head raw r) q r n L+q≤
      (word b (Start.offset (Mirror.head raw r) q r n L)).val at fS
    rw [word_exact H.fit] at fS
    have dq := Mirror.table_end raw q r n L
    apply mm a
    rcases hA with h|h|h
    · unfold MirrorFrame.low at h
      omega
    · omega
    · omega
  refine ⟨t,run,H',U',BaseTranspose.push (BaseTranspose.keep B baseFit ?_) o,fr⟩
  intro a ha _
  have hs := Nat.mul_le_mul_left (C.history.length+1) (Nat.zero_le (Rows.stride r q L))
  rw [Nat.mul_zero] at hs
  apply fr a (Or.inr (by omega)) (Or.inr (by omega))

end WMI.PivotCache.CrossBlock
