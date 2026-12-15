import WMI.CostProfileNumericalRoom

/-! Exact separation of the measured profile overhead from any
implementation of the residual kernel. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.TensorPrune WMI.TensorPrune.Order
variable {F : Type} [Field F] {q r n h l b c : ℕ}

def residualTree (fee : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => 2*residualTree fee h+fee h

theorem callback_cost (g : Layout) (l : ℕ) (fee : ℕ → ℕ) (h : ℕ) :
    callbackBill g l fee h+22 ≤
      2^h*(22*g.packets+9*(l+1)+66+17*h)+residualTree fee h := by
  induction h with
  | zero => simp [callbackBill,residualTree]
  | succ h ih =>
    have hp : height h.succ=2^h.succ := height_eq _
    rw [callbackBill,residualTree,hp]
    calc
      _ = 2*(callbackBill g l fee h+22)+fee h+17*2^(h+1) := by omega
      _ ≤ 2*(2^h*(22*g.packets+9*(l+1)+66+17*h)+residualTree fee h)+fee h+17*2^(h+1) :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _) _
      _ = _ := by rw [Nat.pow_succ];ring

theorem packet_rank (hr : 0<r) (hn : r≤n) :
    r*r*Rows.parts n (Nat.sqrt r) ≤ 12*n*r*Nat.sqrt r := by
  let L := Nat.sqrt r
  let p := Rows.parts n L
  have hL : 0<L := Nat.sqrt_pos.mpr hr
  have hLn : L≤n := (Nat.sqrt_le_self r).trans hn
  have hpl : p*L ≤ n+L-1 := Nat.div_mul_le_self _ _
  have hpN : p*L ≤ 3*n := by omega
  have hsq : r < (L+1)*(L+1) := Nat.lt_succ_sqrt _
  have hs : r≤4*L*L := by
    have hh := Nat.mul_le_mul (show L+1≤2*L by omega) (show L+1≤2*L by omega)
    nlinarith
  change r*r*p≤12*n*r*L
  calc
    _ ≤ r*(4*L*L)*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r hs)
    _ = (4*L*r)*(p*L) := by ring
    _ ≤ (4*L*r)*(3*n) := Nat.mul_le_mul_left _ hpN
    _ = _ := by ring

omit [Field F] in
theorem independently_paid (e : F ≃ Fin q) (fee : ℕ → ℕ)
    (hr : 0<r) (hn : r≤n) (hR : r*r≤2^h) (hZ : 2^h<2*(r*r))
    (hw : 2^l<b) (hb : b≤c*logUnit n) :
    selectorBill e r n h l fee ≤ residualTree fee h +
      (1200+100*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r +
      (500+40*c)*logUnit n*r^4 := by
  let v := Setup.layout q r n
  let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
  let X := n*r*Nat.sqrt r
  let V := logUnit n*r^4
  let Z := 2^h
  have zsmall : Z≤2*(r*r) := hZ.le
  have Lpos : 1≤logUnit n := by unfold logUnit;omega
  have r2 : r*r≤r^4 := by rw [←pow_two];exact Nat.pow_le_pow_right (by omega) (by decide)
  have r4 : 1≤r^4 := Nat.one_le_pow _ _ hr
  have V1 : 1≤V := Nat.mul_pos (by omega) (by omega)
  have Vr : r^4≤V := Nat.le_mul_of_pos_left _ (by omega)
  have Vl : logUnit n≤V := Nat.le_mul_of_pos_right _ (by omega)
  have ZA : Z≤2*V := by omega
  have hZ' : h≤Z := Nat.lt_two_pow_self.le
  have ll : l≤c*logUnit n := Nat.lt_two_pow_self.le.trans (hw.le.trans hb)
  have ll' : l≤c*V := ll.trans (Nat.mul_le_mul_left c Vl)
  have ll₁ : l+1≤(c+1)*logUnit n := by rw [Nat.add_mul,Nat.one_mul];omega
  have B₁ : Z*h≤4*V := by
    have hh : h≤2*(r*r) := hZ'.trans zsmall
    exact (Nat.mul_le_mul zsmall hh).trans (by
      rw [show 2*(r*r)*(2*(r*r))=4*r^4 by ring]
      exact Nat.mul_le_mul_left _ Vr)
  have B₂ : Z*(l+1)≤2*(c+1)*V := calc
    _ ≤ (2*(r*r))*((c+1)*logUnit n) := Nat.mul_le_mul zsmall ll₁
    _ ≤ (2*r^4)*((c+1)*logUnit n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r2)
    _ = _ := by unfold V;ring
  have PP : (r*r)*g.packets≤12*X := by
    rw [show g.packets=Rows.parts n (Nat.sqrt r) from rfl]
    simpa only [X,Nat.mul_assoc] using packet_rank hr hn
  have B₃ : Z*g.packets≤24*X := calc
    _ ≤ (2*(r*r))*g.packets := Nat.mul_le_mul_right _ zsmall
    _ = 2*((r*r)*g.packets) := by ac_rfl
    _ ≤ _ := by have := Nat.mul_le_mul_left 2 PP;omega
  have B₄ : Zero.count v r n Z≤12*X :=
    (Zero.extra_bound v hR hZ).trans PP
  have Pad : (3*q+4)*Zero.count v r n Z ≤ (36*q+48)*X := calc
    _ ≤ (3*q+4)*(12*X) := Nat.mul_le_mul_left _ B₄
    _ = _ := by ring
  have overheadN : overhead h≤90*V := by
    have hA := overhead_exact h
    change overhead h+40=45*Z at hA
    omega
  have callback : callbackBill g l fee h ≤ residualTree fee h +
      22*(Z*g.packets)+9*(Z*(l+1))+66*Z+17*(Z*h) := by
    have hC := callback_cost g l fee h
    refine (Nat.le_add_right _ 22).trans (hC.trans ?_)
    change Z*(22*g.packets+9*(l+1)+66+17*h)+residualTree fee h ≤ _
    exact le_of_eq (by ring)
  have cbnd : callbackBill g l fee h ≤ residualTree fee h + 528*X + (18*c+218)*V := by
    calc
      _ ≤ residualTree fee h +22*(24*X)+9*(2*(c+1)*V)+66*(2*V)+17*(4*V) := by
        exact callback.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ B₃) _) (Nat.mul_le_mul_left _ B₂))
            (Nat.mul_le_mul_left _ ZA)) (Nat.mul_le_mul_left _ B₁))
      _ = _ := by ring
  have denom : 7*l ≤ (7*c)*V := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 7 ll'
  have hcnt : 5*h ≤ 10*V := by omega
  change (155+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r +
    (41+5*h+7*l)+(16+(3*q+4)*Zero.count v r n Z)+2+
      (callbackBill g l fee h+overhead h+7)+13 ≤
    residualTree fee h+(1200+100*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r+(500+40*c)*logUnit n*r^4
  have hX : X=n*r*Nat.sqrt r := rfl
  have hV : V=logUnit n*r^4 := rfl
  nlinarith only [cbnd,overheadN,Pad,denom,hcnt,V1,hX,hV]

end WMI.Cost.ProfileDriver

