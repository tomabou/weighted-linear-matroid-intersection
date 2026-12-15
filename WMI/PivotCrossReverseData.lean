import WMI.PivotCrossPrepared
import WMI.PivotReverseGather
import WMI.PivotReverseU

/-! Data correspondence for a native reverse-orientation cut. The Step
keeps physical basis rows in priority order; holes do not move. The
transposed V rows are gathered only for the actual query tape. -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n rows p L valid before off vp vs up us zp zs : ℕ}
  {s : State b} {e : F ≃ Fin q} {C : Cache F r n}
  {hL : 0<L} {hb : L≤b}

def targetOrder (r j : ℕ) : Option (Fin r) :=
  if h : j<r then some ⟨j,h⟩ else none

def BaseTranspose (e : F ≃ Fin q) (C : Cache F r n) (s : State b)
    (base L : ℕ) (hL : 0<L) (hb : L≤b) : Prop :=
  ∀ (x : Fin n) (y : Fin r),
    Enc (Image.codec e) s (word b (base+x.val*Rows.stride r q L+(y.val/L)*q))
      ⟨y.val%L,(Nat.mod_lt _ hL).trans_le hb⟩ (C.base y x)

def reverseD (C : Cache F r n) (R : Fin rows→Fin n)
    (before off L p valid : ℕ) : Cache F rows ((p+1)*L) :=
  pull R (shortEmbed (targetOrder r) before off (p*L+valid) L) (transposed C)

private theorem physical (hL : 0<L) {first block lane : ℕ} (hl : lane<L) :
    (first*L+(block*L+lane))/L=first+block ∧
      (first*L+(block*L+lane))%L=lane := by
  rw [show first*L+(block*L+lane)=L*(first+block)+lane by ring,
    Nat.mul_add_div hL,Nat.mul_add_mod,Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem suffix_of_reverse
    (U : ReverseU.Image e C s up L hL hb)
    (B : BaseTranspose e C s zp L hL hb)
    (R : Fin rows→Fin n) (ids : ℕ→ℕ) (map : ∀ i : Fin rows, ids i.val=(R i).val)
    (interval : before*L+off+(p*L+valid)≤r) :
    let D := reverseD C R before off L p valid
    let T := transposed C
    let RF := fun (i : Fin D.history.length) (j : ℕ) =>
      (targetOrder r (before*L+j)).elim 0
        (T.right (Fin.cast (pull_length R (shortEmbed (targetOrder r) before off (p*L+valid) L)) i))
    let BF := fun (i : Fin rows) (j : ℕ) => (targetOrder r (before*L+j)).elim 0 (T.base (R i))
    SuffixData e L valid D s off (up+before*q) (Rows.stride r q L)
      (zp+before*q) (Rows.stride r q L) ids RF BF := by
  dsimp only
  simp only [reverseD]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j lane hl _ live
    let a := before*L+(j.val*L+lane.val)
    have hlt : a<r := by unfold a;omega
    let z : Fin r := ⟨a,hlt⟩
    let k : Fin (transposed C).history.length :=
      Fin.cast (pull_length R (shortEmbed (targetOrder r) before off (p*L+valid) L)) i
    have E := U (Fin.cast (transposed_length C) k) z
    have ph := physical hL (first:=before) (block:=j.val) hl
    have laneEq : (⟨z.val%L,(Nat.mod_lt _ hL).trans_le hb⟩ : Fin b)=lane := Fin.ext ph.2
    rw [laneEq] at E
    have addr : up+(Fin.cast (transposed_length C) k).val*Rows.stride r q L+(z.val/L)*q =
        up+before*q+id i.val*Rows.stride r q L+j.val*q := by
      change up+i.val*Rows.stride r q L+
        ((before*L+(j.val*L+lane.val))/L)*q=_
      rw [ph.1,Nat.add_mul before j.val q]
      simp only [id_eq]
      omega
    rw [addr,← transposed_right C] at E
    have isSome : targetOrder r (before*L+(j.val*L+lane.val))=some z := by
      unfold targetOrder
      exact dite_eq_left (show before*L+(j.val*L+lane.val)<r from hlt)
    simp only [isSome,Option.elim_some]
    exact E
  · intro i j lane hl _ live
    let a := before*L+(j.val*L+lane.val)
    have hlt : a<r := by unfold a;omega
    let z : Fin r := ⟨a,hlt⟩
    have E := B (R i) z
    have ph := physical hL (first:=before) (block:=j.val) hl
    have laneEq : (⟨z.val%L,(Nat.mod_lt _ hL).trans_le hb⟩ : Fin b)=lane := Fin.ext ph.2
    rw [laneEq] at E
    have addr : zp+(R i).val*Rows.stride r q L+(z.val/L)*q =
        zp+before*q+ids i.val*Rows.stride r q L+j.val*q := by
      rw [map]
      change zp+(R i).val*Rows.stride r q L+
        ((before*L+(j.val*L+lane.val))/L)*q=_
      rw [ph.1,Nat.add_mul before j.val q]
      omega
    rw [addr] at E
    have isSome : targetOrder r (before*L+(j.val*L+lane.val))=some z := by
      unfold targetOrder
      exact dite_eq_left (show before*L+(j.val*L+lane.val)<r from hlt)
    simp only [isSome,Option.elim_some]
    exact E
  · intro i j
    rw [pull_right]
    unfold Slice.zeroAfter shortEmbed
    by_cases h : j.val<p*L+valid
    · rw [ite_eq_left (by omega),ite_eq_left h,Nat.add_assoc]
    · rw [ite_eq_right (by omega),ite_eq_right h]
      rfl
  · intro i j
    change Slice.zeroAfter off (p*L+valid)
      (fun i j => (targetOrder r (before*L+j)).elim 0 ((transposed C).base (R i))) i (off+j.val) =
      (shortEmbed (targetOrder r) before off (p*L+valid) L j).elim 0 ((transposed C).base (R i))
    unfold Slice.zeroAfter shortEmbed
    by_cases h : j.val<p*L+valid
    · rw [ite_eq_left (by omega),ite_eq_left h,Nat.add_assoc]
    · rw [ite_eq_right (by omega),ite_eq_right h]
      rfl

end WMI.PivotCache.CrossBlock
