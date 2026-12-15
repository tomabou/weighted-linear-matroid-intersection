import WMI.TensorDivide
import WMI.PackedPeek
import WMI.CostProfileResident

/-! Read an actual selected column from a row of a resident packed tensor, using
native division and one-hot plane lookup, without reading other packets. -/
namespace WMI.TensorPrune.PickLane

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.ProfileDriver

def setup : List Op :=
  [.alu .add 231 243 239, .alu .add 233 244 239]

def code (q : ℕ) : Cmd :=
  .seq Divide.whole (.seq (block setup) (Peek.code q))

theorem read_lane {F : Type} [Field F] {b q rows src : ℕ} {s : State b}
    (e : F ≃ Fin q) {g : Layout} {M : Matrix (Fin rows) (Fin g.columns) F}
    (hM : PackedMat e s g src M) (i : Fin rows) (j : Fin g.columns)
    (hrow : s.reg 230 = word b (src+i.val*rowWords g q))
    (hcol : s.reg 240 = word b j.val)
    (hL : s.reg 242 = word b g.lanes)
    (hq : s.reg 232 = word b q) (hzero : s.reg 239 = word b 0)
    (hb : 1<b) (hpos : 0<g.lanes) (hwidth : g.lanes≤b)
    (hcover : g.columns≤g.packets*g.lanes) (hcolfit : j.val<2^b)
    (hfit : src+rows*rowWords g q≤2^b) :
    ∃ t k, Exec (code q) s k t ∧ k≤17*b+13+7*q ∧
      t.reg 234=word b (e (M i j)).val ∧ t.mem=s.mem := by
  let lane : Fin b := ⟨j.val % g.lanes,(Nat.mod_lt _ hpos).trans_le hwidth⟩
  let packet := j.val/g.lanes
  have hslot : packet*g.lanes+lane.val=j.val := by
    dsimp [packet,lane]
    have := Nat.mod_add_div j.val g.lanes
    rwa [Nat.mul_comm, Nat.add_comm] at this
  have hp : packet<g.packets := by
    dsimp [packet]
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    exact j.isLt.trans_le hcover
  have hA : src+i.val*rowWords g q+packet*q+q≤2^b := by
    have h₁ := Nat.mul_le_mul_right q (show packet+1≤g.packets by omega)
    have h₂ := Nat.mul_le_mul_right (rowWords g q) (show i.val+1≤rows from i.isLt)
    rw [Nat.succ_mul] at h₁ h₂
    unfold rowWords at *
    omega
  obtain ⟨u,k,he,hk,hD,hm⟩ := Divide.exec_whole hcol hL hb hcolfit hpos
    (hwidth.trans_lt Nat.lt_two_pow_self)
  let t := execute setup u
  have su (z : Reg) (hz : z.val<240) : u.reg z = s.reg z :=
    Rows.saved he z (Divide.saves z (.inl hz))
  have hP : Peek.Input t (src+i.val*rowWords g q) packet q lane := by
    constructor
    · exact (su _ (by decide)).trans hrow
    · change Bin.eval .add (u.reg 243) (u.reg 239) = _
      rw [hD.quot,su _ (by decide),hzero,wAdd,Nat.add_zero]
    · exact (su _ (by decide)).trans hq
    · change Bin.eval .add (u.reg 244) (u.reg 239) = _
      rw [hD.rest,su _ (by decide),hzero,wAdd,Nat.add_zero]
  have hmem : t.mem=s.mem := hm
  have hj : packet*g.lanes+lane.val<g.columns := hslot ▸ j.isLt
  have hEnc : Enc (Image.codec e) t (word b (src+i.val*rowWords g q+packet*q)) lane (M i j) := by
    have hindex : (⟨packet*g.lanes+lane.val,hj⟩ : Fin g.columns) = j := Fin.ext hslot
    have H := hM i packet hp lane (Nat.mod_lt _ hpos) hj
    rw [hindex] at H
    intro z
    unfold hit
    rw [hmem]
    exact H z
  obtain ⟨out,hout,hval,hf,_⟩ := Peek.peek_exec e hP hEnc hA
  exact ⟨out,_,.seq he (.seq (block_exec _ _) hout),by simp only [setup,List.length_cons,List.length_nil]; omega,hval,hf.trans hmem⟩

end WMI.TensorPrune.PickLane
