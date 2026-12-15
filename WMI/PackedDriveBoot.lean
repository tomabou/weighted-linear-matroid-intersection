import WMI.PackedPadRAM
import WMI.PackedDrive

/-! # Compute the pad depth, arena and tape pointer before the row-major run -/
namespace WMI.Packed.DriveBoot
open WMI.RAM WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Arena WMI.Packed.Evaluation
open WMI.Packed.Transfer WMI.Packed.Walk

variable {F : Type} [CommSemiring F] {b bank z0 h r i j k q a u p l w X Y : ℕ}
variable {s : State b}

/-- Raw operands need only their numerical addresses and exact dimensions. -/
structure Input (s : State b) (bank z0 u X Y p l w : ℕ) : Prop where
  alphabet : s.reg 50 = word b bank
  zero : s.reg 56 = word b z0
  scale : s.reg 120 = word b u
  left : s.reg 124 = word b X
  right : s.reg 125 = word b Y
  rows : s.reg 127 = word b p
  inner : s.reg 128 = word b l
  columns : s.reg 129 = word b w

def reserve (q r : ℕ) : List Op :=
  [.lit 134 (2*r),.alu .mul 134 134 93,.alu .add 126 86 134,
   .alu .add 135 126 93,.lit 136 q,.alu .mul 20 135 136]

def plan (a q r : ℕ) : Cmd :=
  .seq (PadRAM.code a) (.seq (Arena.prepare q r) (block (reserve q r)))

def program (a : ℕ) (c : Codec F) (R : Recipe F i j k r) (enc : F ≃ Fin q) : Cmd :=
  .seq (plan a q r) (Transfer.code c R enc)

def DepthFits (a u h : ℕ) : Prop :=
  u ≤ a^h ∧ a^h < a*u ∧ ∀ k < h, a^k < u

def physical (bank q r h : ℕ) : ℕ := Arena.wires bank q r h+r^h
def cursor (bank q r h : ℕ) : ℕ := physical bank q r h*q

omit [CommSemiring F] in
private theorem reserved (q : ℕ) (H : Entry s bank
    (first bank q) (second bank q r h) (output bank q r h) (temp bank q r h) z0 r h) :
    let t := execute (reserve q r) s
    t.reg 126 = word b (Arena.wires bank q r h) ∧
    t.reg 20 = word b (cursor bank q r h) := by
  intro t
  have hz : t.reg 126 = word b (Arena.wires bank q r h) := by
    change Bin.eval .add (s.reg 86) (Bin.eval .mul (word b (2*r)) (s.reg 93)) = _
    rw [H.heap,H.stride,wMul,wAdd]
    rfl
  refine ⟨hz,?_⟩
  change Bin.eval .mul (Bin.eval .add (t.reg 126) (s.reg 93)) (word b q) = _
  rw [hz,H.stride,wAdd,wMul]
  rfl

omit [CommSemiring F] in
theorem plan_exec (q r : ℕ) (ha : 2 ≤ a) (hu : 0 < u) (H : Input s bank z0 u X Y p l w)
    (huFit : a*u ≤ 2^b) :
    ∃ h t, DepthFits a u h ∧
      Exec (plan a q r) s (26+9*h) t ∧ t.mem = s.mem ∧
      Entry t bank (first bank q) (second bank q r h) (output bank q r h) (temp bank q r h) z0 r h ∧
      Targets t X Y (Arena.wires bank q r h) p l w ∧
      t.reg 61 = word b h ∧ t.reg 20 = word b (cursor bank q r h) := by
  obtain ⟨h,v,ep,hReady,h₀,h₁,h₂,hm⟩ := PadRAM.depth_exec ha hu H.scale huFit
  have hh : h < 2^b := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left ha h).trans (h₁.trans_le huFit).le)
  obtain ⟨t,et,hE,_,hD,hmem⟩ := Arena.prepare_exec q r
    ((Rows.saved ep 50 (PadRAM.saves _ _ (by decide))).trans H.alphabet)
    ((Rows.saved ep 56 (PadRAM.saves _ _ (by decide))).trans H.zero) (word_round _).symm hReady.depth hh
  let u := execute (reserve q r) t
  obtain ⟨h₃,h₄⟩ := reserved q hE
  have hex : Exec (plan a q r) s (26+9*h) u := by
    rw [show 26+9*h=(6+5*h)+((14+4*h)+(reserve q r).length) by simp [reserve]; omega]
    exact .seq ep (.seq et (block_exec _ _))
  refine ⟨h,u,⟨h₀,h₁,h₂⟩,hex,hmem.trans hm,?_,?_,hD,h₄⟩
  · exact ⟨hE.coeff,hE.left,hE.right,hE.out,hE.heap,hE.zero,hE.stride⟩
  · refine ⟨?_,?_,h₃,?_,?_,?_⟩
    · exact (Rows.saved et 124 rfl).trans ((Rows.saved ep 124 (PadRAM.saves _ _ (by decide))).trans H.left)
    · exact (Rows.saved et 125 rfl).trans ((Rows.saved ep 125 (PadRAM.saves _ _ (by decide))).trans H.right)
    · exact (Rows.saved et 127 rfl).trans ((Rows.saved ep 127 (PadRAM.saves _ _ (by decide))).trans H.rows)
    · exact (Rows.saved et 128 rfl).trans ((Rows.saved ep 128 (PadRAM.saves _ _ (by decide))).trans H.inner)
    · exact (Rows.saved et 129 rfl).trans ((Rows.saved ep 129 (PadRAM.saves _ _ (by decide))).trans H.columns)

theorem exec (c : Codec F) (R : Recipe F i j k r) (enc : F ≃ Fin q) (hcq : c.symbols.length = q)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (ha : 2 ≤ a) (hu : 0 < u) (H : Input s bank z0 u X Y p l w) (huFit : a*u ≤ 2^b) (hb : 2 < b)
    (room : ∀ h, DepthFits a u h →
      Room (physical bank q r h) bank q (first bank q) (second bank q r h) (output bank q r h)
        (temp bank q r h) z0 r h i j k p l w X Y (Arena.wires bank q r h))
    (safe : ∀ h, DepthFits a u h → cursor bank q r h+4*records i j k r h < 2^b ∧ r^h < 2^b)
    (lay : ∀ m, m*c.symbols.length ≤ 2^b → Layout c m b) :
    ∃ h t n, DepthFits a u h ∧ Exec (program a c R enc) s n t ∧ n ≤ 26+9*h+charge c i j k r h ∧
      ∀ (lane : Fin b) (d : Values F (physical bank q r h))
        (M : Matrix (Fin p) (Fin l) F) (N : Matrix (Fin l) (Fin w) F),
        Represents c s lane d → Constants d enc bank z0 → flat d X M → flat d Y N →
        ∀ (row : Fin p) (col : Fin w) (wire : Fin (physical bank q r h)),
          wire.val = Arena.wires bank q r h+(row.val*j^h+col.val) →
          Enc c t (base c b wire) lane ((M*N) row col) := by
  obtain ⟨h,v,hh,ev,hm,hE,hT,hD,hp⟩ := plan_exec q r ha hu H huFit
  obtain ⟨hf,hR⟩ := safe h hh
  have hhh : h < 2^b := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left ha h).trans (hh.2.1.trans_le huFit).le)
  have hlo : physical bank q r h*c.symbols.length ≤ cursor bank q r h := by rw [hcq]; rfl
  obtain ⟨t,n,et,hcost,hout⟩ := Transfer.exec_all c enc hcq R hi hj hk h₁ h₂ h₃ h₄ hE hT hD hp
    (lay _ (hlo.trans (by omega))) hlo hb hhh hR hf (room h hh)
  refine ⟨h,t,_,hh,.seq ev et,by omega,?_⟩
  intro lane d M N hv
  refine hout lane d M N ?_
  intro wire val hval z
  change (v.mem _).val.testBit lane.val = true ↔ z = val
  rw [hm]
  exact hv wire val hval z

end WMI.Packed.DriveBoot

