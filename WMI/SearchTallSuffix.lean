import WMI.SearchTallInstall
import WMI.PivotCrossPermuteRows

/-!
# Frozen reverse basis map: only the baseline needs a packed transpose

Tall products consume the *broadcast* U sheet in physical order and
the selected rows of unmodified Vᵀ. There is no requirement of an
additional packed Uᵀ image in this order.
-/
namespace WMI.Search.Gather.Tall.Fixed
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}
variable {T : Config} {inner : Cmd} {α time : ℝ} {N space : ℕ}
variable {quota : ℝ}
open WMI.PivotCache.CrossBlock
variable {off before valid base upL raw vt h fee L : ℕ} {W : Numeric.Warp} {M : Meta}
variable {origin : State b}

variable {D : Cache K a ((p+1)*2^H)} {f : Fin a → ℕ → K}


variable {hL : 0<L} {w : L≤b} {ρ : Equiv.Perm (Fin r)}

private theorem physical (hL : 0<L) {first block lane : ℕ} (hl : lane<L) :
    (first*L+(block*L+lane))/L=first+block ∧
      (first*L+(block*L+lane))%L=lane := by
  rw [show first*L+(block*L+lane)=L*(first+block)+lane by ring,
    Nat.mul_add_div hL,Nat.mul_add_mod,Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl,Nat.add_zero]
  exact ⟨rfl,rfl⟩


theorem suffix (B : BaseTranspose enc C s base L hL w)
    (R : Fin a→Fin n) (ids : ℕ→ℕ) (map : ∀ i : Fin a, ids i.val=(R i).val)
    (interval : before*L+off+(p*L+valid)≤r) :
    let D := reverseD C R before off L p valid
    let BF := fun (i : Fin a) (j : ℕ) =>
      (targetOrder r (before*L+j)).elim 0 ((transposed C).base (R i))
    Slice.PartialSource enc s (base+before*q) (Rows.stride r q L)
      off L a (p+1) (p*L+valid) ids BF ∧
    ∀ (i : Fin a) (j : Fin ((p+1)*L)),
      Slice.zeroAfter off (p*L+valid) BF i (off+j.val)=D.base i j := by
  dsimp only [reverseD]
  constructor
  · intro i j lane hl _ live
    let a := before*L+(j.val*L+lane.val)
    have hlt : a<r := by unfold a;omega
    let z : Fin r := ⟨a,hlt⟩
    have E := B (R i) z
    have ph := physical hL (first:=before) (block:=j.val) hl
    have laneEq : (⟨z.val%L,(Nat.mod_lt _ hL).trans_le w⟩ : Fin b)=lane := Fin.ext ph.2
    rw [laneEq] at E
    have addr : base+(R i).val*Rows.stride r q L+(z.val/L)*q =
        base+before*q+ids i.val*Rows.stride r q L+j.val*q := by
      rw [map]
      change base+(R i).val*Rows.stride r q L+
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
    change Slice.zeroAfter off (p*L+valid)
      (fun i j => (targetOrder r (before*L+j)).elim 0 ((transposed C).base (R i))) i (off+j.val) =
      (shortEmbed (targetOrder r) before off (p*L+valid) L j).elim 0 ((transposed C).base (R i))
    unfold Slice.zeroAfter shortEmbed
    by_cases h : j.val<p*L+valid
    · rw [ite_eq_left (by omega),ite_eq_left h,Nat.add_assoc]
    · rw [ite_eq_right (by omega),ite_eq_right h]
      rfl



def axes (ρ : Equiv.Perm (Fin r)) (C : Cache K r n) :=
  permuteAxes ρ (Equiv.refl _) C

theorem length (ρ : Equiv.Perm (Fin r)) (C : Cache K r n) :
    (axes ρ C).history.length=C.history.length := axes_length _ _ _

theorem no_v_update (image : ReverseV.Image enc C s vt H hb) :
    ReverseV.Image enc (axes ρ C) s vt H hb := by
  intro j i
  unfold axes permuteAxes at j ⊢
  rw [pull_right,Option.elim_some]
  exact image (Fin.cast (length ρ C) j) i

def Broadcast (enc : K ≃ Fin q) (C : Cache K r n) (s : State b) (up L : ℕ) :=
  ∀ (i : Fin r) (j : Fin C.history.length) (l : Fin b), l.val<L →
    Enc (Image.codec enc) s (word b (up+i.val*Start.leftStride q r+j.val*q)) l (C.left i j)

omit [Field K] in
theorem move (live : Broadcast enc C origin up L)
    (count : C.history.length≤r+1)
    (room : up+r*Start.leftStride q r≤h)
    (fit : h<2^b) (fr : Numeric.Held h origin s) :
    Broadcast enc C s up L := by
  intro i j l hl
  have row := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt i.isLt)
  have col := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (j.isLt.trans_le count))
  rw [Nat.succ_mul] at row col
  change j.val*q+q≤Start.leftStride q r at col
  exact PlaneTerm.enc_keep enc (by omega) (fun z _ _ => fr z (by omega)) (live i j l hl)

end WMI.Search.Gather.Tall.Fixed
