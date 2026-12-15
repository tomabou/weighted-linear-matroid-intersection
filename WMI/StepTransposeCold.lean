import WMI.StepTransposeRect

/-! The rectangle takes unpadded runtime dimensions. Both packet counts
are calculated in a constant number of checked word operations. Only the
physical padding specified by `Rect.Room` is addressed; nothing enumerates
or writes absent scalar entries. -/
namespace WMI.StepTranspose.Rect

open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b q H z y p d w : ℕ} {s t : State b}

structure ColdArgs (s : State b) (p d w q H z y : ℕ) : Prop where
  src : s.reg 10=word b p
  dst : s.reg 11=word b d
  work : s.reg 12=word b w
  planes : s.reg 13=word b q
  rows : s.reg 14=word b z
  cols : s.reg 15=word b y
  lanes : s.reg 16=word b (2^H)
  depth : s.reg 17=word b H

def ceilSetup : List Op :=
  [.lit 18 1,.alu .add 14 14 16,.alu .sub 14 14 18,.alu .shr 14 14 17,
    .alu .add 15 15 16,.alu .sub 15 15 18,.alu .shr 15 15 17]

def cold : Cmd := .seq (block ceilSetup) code

private theorem count_word (n h : ℕ) (hb : h<b) (f : n+2^h < 2^b) :
    Bin.eval .shr (Bin.eval .sub (Bin.eval .add (word b n) (word b (2^h))) (word b 1)) (word b h) =
      word b (Rows.parts n (2^h)) := by
  have one : 1≤n+2^h := (Nat.two_pow_pos h).trans_le (Nat.le_add_left _ _)
  rw [wAdd,wSub f one]
  have hf : n+2^h-1<2^b := by omega
  have hh := hb.trans (Nat.lt_two_pow_self (n:=b))
  change (if (word b h).val < b then word b ((word b (n+2^h-1)).val >>> (word b h).val) else word b 0) = _
  rw [word_exact hh,word_exact hf,ite_eq_left hb,Nat.shiftRight_eq_div_pow]
  rfl

theorem ceil_args (A : ColdArgs s p d w q H z y)
    (h : 2^H≤b) (fz : z+2^H<2^b) (fy : y+2^H<2^b) :
    Args (execute ceilSetup s) p d w q H (Rows.parts z (2^H)) (Rows.parts y (2^H)) := by
  have hb := (Nat.lt_two_pow_self (n:=H)).trans_le h
  refine ⟨A.src,A.dst,A.work,A.planes,?_,?_,A.lanes,A.depth⟩
  · change Bin.eval .shr (Bin.eval .sub (Bin.eval .add (s.reg 14) (s.reg 16)) (word b 1)) (s.reg 17) = _
    rw [A.rows,A.lanes,A.depth,count_word _ _ hb fz]
  · change Bin.eval .shr (Bin.eval .sub (Bin.eval .add (s.reg 15) (s.reg 16)) (word b 1)) (s.reg 17) = _
    rw [A.cols,A.lanes,A.depth,count_word _ _ hb fy]

theorem cover (n L : ℕ) (hL : 0<L) : n ≤ Rows.parts n L*L := by
  unfold Rows.parts
  have h := Nat.div_add_mod (n+L-1) L
  have a := Nat.mod_lt (n+L-1) hL
  rw [Nat.mul_comm L _] at h
  omega

theorem cold_bound (z y H : ℕ) :
    21+Grid.cost (2^H) H (Rows.parts z (2^H)) (Rows.parts y (2^H)) ≤
      100*(z*y/(2^H)+z+y+2^H)*(H+1) := by
  let L := 2^H
  let Z := Rows.parts z L
  let Y := Rows.parts y L
  let E := z*y/L+z+y+L
  change 21+Grid.cost L H Z Y ≤ 100*E*(H+1)
  have hL : 0<L := Nat.two_pow_pos _
  have e : 1 ≤ E := hL.trans_le (Nat.le_add_left _ _)
  have a := Transfer.grid_charge 1 z y H
  change 1*Z*Y*Transfer.Bound L H ≤ 64*1*E*(H+1) at a
  simp only [Nat.one_mul,Nat.mul_one] at a
  have hz : Z ≤ E := (Rows.parts_le hL).trans
    ((Nat.le_add_left z (z*y/L)).trans ((Nat.le_add_right _ y).trans (Nat.le_add_right _ L)))
  have hzy : Z*Y ≤ E := (by simpa using Nat.mul_le_mul_right (Z*Y) hL : Z*Y≤L*(Z*Y)).trans
    (Transfer.packet_count z y L hL)
  have hej : E ≤ E*(H+1) := by simpa using Nat.mul_le_mul_left E (Nat.succ_pos H)
  have h₂₂ : 22 ≤ 22*(E*(H+1)) := by simpa using Nat.mul_le_mul_left 22 (e.trans hej)
  have h₉ : 9*Z ≤ 9*(E*(H+1)) := Nat.mul_le_mul_left _ (hz.trans hej)
  have h₅ : 5*(Z*Y) ≤ 5*(E*(H+1)) := Nat.mul_le_mul_left _ (hzy.trans hej)
  rw [show 21+Grid.cost L H Z Y=22+9*Z+Z*Y*Transfer.Bound L H+5*(Z*Y) by
    unfold Grid.cost Stripe.cost;ring]
  rw [show 100*E*(H+1) =
     22*(E*(H+1))+9*(E*(H+1))+64*E*(H+1)+5*(E*(H+1)) by ring]
  omega

theorem cold_exec (A : ColdArgs s p d w q H z y)
    (R : Room b q p d w (2^H) (Rows.parts z (2^H)) (Rows.parts y (2^H)))
    (fz : z+2^H<2^b) (fy : y+2^H<2^b) :
    ∃ t ticks, Exec cold s ticks t ∧ ticks≤100*(z*y/(2^H)+z+y+2^H)*(H+1) ∧
      (∀ r<z,∀ c<y,
        bit (t.mem (slot b d q (Rows.parts z (2^H)) c (r/(2^H)))) (r%(2^H)) =
        bit (s.mem (slot b p q (Rows.parts y (2^H)) r (c/(2^H)))) (c%(2^H))) ∧
      Grid.Frame s t d w (Rows.parts z (2^H)*q) q (2^H*(Rows.parts z (2^H)*q)) (2^H)
        (Rows.parts z (2^H)) (Rows.parts y (2^H)) := by
  obtain ⟨t,k,run,cost,view,frame⟩ := exec (ceil_args A R.size fz fy) R
  have β := cold_bound z y H
  refine ⟨t,7+k,.seq (block_exec _ _) run,by omega,?_,frame⟩
  intro r hr c hc
  exact view r (hr.trans_le (cover z _ (Nat.two_pow_pos H))) c
    (hc.trans_le (cover y _ (Nat.two_pow_pos H)))

end WMI.StepTranspose.Rect
