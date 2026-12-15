import WMI.CostProfileSelector

/-! Explicit polynomial address bound for the selector and compact
gather. This is independent of the still-external residual arena. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.TensorPrune
variable {F : Type} [Field F] {b q r n d h : ℕ} {a : Problem F r n}

theorem fixedCoeff (q : ℕ) : 3*q+40≤2^(q+6) := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.pow_succ];omega

theorem tail_bound (q : ℕ) (hr : 0<r) (hn : r≤n) (_hR : r*r≤2^h) (hZ : 2^h<2*(r*r)) :
    Boot.finish (Setup.layout q r n) q n (2^h) h+q+Gather.size r*r^2 ≤ (3*q+40)*(n+2)^4 := by
  let v := Setup.layout q r n
  let X := n+2
  have X1 : 1≤X := by unfold X;omega
  have nX : n≤X := by unfold X;omega
  have rX : r≤X := hn.trans nX
  have r2X : r*r≤X^2 := by rw [pow_two];exact Nat.mul_le_mul rX rX
  have r4X : r^4≤X^4 := Nat.pow_le_pow_left rX _
  have X2 : X^2≤X^4 := Nat.pow_le_pow_right X1 (by decide)
  have X3 : X^3≤X^4 := Nat.pow_le_pow_right X1 (by decide)
  have XX : X≤X^4 := by rw [←pow_one X] at nX;simpa only [pow_one] using
      (Nat.pow_le_pow_right X1 (show 1≤4 by decide))
  have L := Setup.size_upper (q:=q) hr hn
  change v.tensor+r*(r*(Input.packets v n*q))≤(q+8)*X^3 at L
  have hT : Boot.stack v q n (2^h) ≤ 2*((q+8)*X^3) := by
    have hs := Nat.mul_le_mul_right (Input.packets v n*q) hZ.le
    unfold Boot.stack
    rw [Nat.mul_assoc 2,Nat.mul_assoc r r] at hs
    omega
  have hP : Input.packets v n≤n := Rows.parts_le (Nat.sqrt_pos.mpr hr)
  have hB : 2*2^h*(2^h+1)≤8*r^4 := Boot.output_reserve hr hZ
  have hM : h+2*2^h≤6*X^4 := by
    have hr2 := r2X.trans X2
    have hh : h≤2*(r*r) := Nat.lt_two_pow_self.le.trans hZ.le
    omega
  have AX : 1≤X^4 := Nat.one_le_pow _ _ (by omega)
  have hG : Gather.size r*r^2≤3*X^4 := by
    have r1 : 1≤r := by omega
    have g : Gather.size r≤3*r := by unfold Gather.size;omega
    have hh : Gather.size r*r^2 ≤ 3*r^3 := calc
      _ ≤ (3*r)*r^2 := Nat.mul_le_mul_right _ g
      _ = _ := by ring
    exact hh.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rX _)).trans (Nat.mul_le_mul_left _ X3))
  have target : Boot.finish v q n (2^h) h+q+Gather.size r*r^2 =
      Boot.stack v q n (2^h)+h+2*2^h+2*2^h*(2^h+1)+Input.packets v n+q+Gather.size r*r^2 := by
    rfl
  change Boot.finish v q n (2^h) h+q+Gather.size r*r^2 ≤ _
  rw [target]
  have hA := Nat.mul_le_mul_left (2*(q+8)) X3
  have hD := Nat.mul_le_mul_left 8 r4X
  have hE := Nat.mul_le_mul_left q AX
  change _ ≤ (3*q+40)*X^4
  nlinarith only [hT,hM,hB,hD,hA,hP,nX,XX,AX,hE,hG]

theorem selector_room (e : F ≃ Fin q) (P : Program) (expo : ℕ) (he : q+10≤expo)
    (hd : Radix.sortExponent d≤expo) (ha : a.admissible d)
    (wide : r≤n.log2*n.log2) (hb : b=wordBits (Cold.factor P q d expo) n) :
    SelectorRoom b q r n := by
  obtain ⟨_,_,hc,_,hq⟩ := Cold.uniform e a P d expo ha.2.1 ha.2.2.1
  rw [←hb] at hc hq
  have hExp : (n+2)^expo<2^b := by omega
  have hP : (3*q+40)*(n+2)^4<2^b := by
    refine (calc
      _ ≤ (n+2)^(q+6)*(n+2)^4 :=
        Nat.mul_le_mul_right _ ((fixedCoeff q).trans (Nat.pow_le_pow_left (by omega) _))
      _ = (n+2)^(q+10) := by rw [←Nat.pow_add]
      _ ≤ (n+2)^expo := Nat.pow_le_pow_right (by omega) he).trans_lt hExp
  have h4 : (n+2)^4<2^b := (Nat.le_mul_of_pos_left _ (by omega : 0<3*q+40)).trans_lt hP
  have h2 : (n+2)^2<2^b :=
    (Nat.pow_le_pow_right (by omega : 0<n+2) (show 2≤4 by decide)).trans_lt h4
  have hsquare : (n+1)*(n+1)<2^b := by
    rw [pow_two] at h2
    exact (Nat.mul_le_mul (by omega) (by omega)).trans_lt h2
  have hbig : (q+8)*(n+2)^3<2^b := by
    refine (Nat.mul_le_mul (by omega : q+8≤3*q+40)
      (Nat.pow_le_pow_right (by omega : 0<n+2) (show 3≤4 by decide))).trans_lt hP
  have h1 := Radix.common_span P q d expo n hd
  rw [←hb] at h1
  have hparts : n.log2≤Radix.baseBits n*Radix.passes d := by
    unfold Radix.baseBits Radix.passes
    nlinarith
  have hL : r.sqrt≤b := by
    have h := Nat.sqrt_le_sqrt wide
    rw [Nat.sqrt_eq] at h
    exact h.trans (hparts.trans h1)
  have hword : 1<b := by
    have h2 : 2≤Radix.baseBits n*Radix.passes d := by
      unfold Radix.baseBits Radix.passes
      nlinarith
    omega
  have hr2 := Nat.mul_le_mul ha.2.1 ha.2.1
  have hp2 : 2*(r*r)≤(n+2)^4 := by
    rw [show 4=2+2 by decide,pow_add]
    have hz : 2≤(n+2)^2 := by rw [pow_two];nlinarith
    have hh : r*r≤(n+2)^2 := by rw [pow_two];nlinarith
    exact Nat.mul_le_mul hz hh
  refine ⟨⟨by rw [pow_two] at h2; have := ha.2.1; nlinarith,
     by rw [pow_two] at h2;nlinarith,hq,hL,hsquare,hbig⟩,hword,hp2.trans h4.le,?_⟩
  intro h hr hZ
  exact (tail_bound q ha.1 ha.2.1 hr hZ).trans_lt hP

end WMI.Cost.ProfileDriver

