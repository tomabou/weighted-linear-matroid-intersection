import WMI.CostProfileOwnedSelector

/-! Polynomial address reserve for all right-residual images, with one
q-word guard after each heap-image slab. This reserve is an address
bound, not a blanket initialization or time charge. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.TensorPrune
variable {F : Type} [Field F] {b q r n d h l : ℕ} {a : Problem F r n}

theorem work_address_bound (hr : 0<r) (hn : r≤n) (hrz : r*r≤2^h) (hz : 2^h<2*(r*r)) :
    let v := Setup.layout q r n
    let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
    workAt g q h ≤ (15*q+40)*(n+2)^5 := by
  let v := Setup.layout q r n
  let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
  let X := n+2
  let Z := 2^h
  have Xpos : 1≤X := by unfold X;omega
  have rX : r≤X := by unfold X;omega
  have nX : n≤X := by unfold X;omega
  have r2 : r*r≤X^2 := by rw [pow_two];exact Nat.mul_le_mul rX rX
  have r4 : r^4≤X^4 := Nat.pow_le_pow_left rX _
  have hp : g.packets ≤ X := (Rows.parts_le (Nat.sqrt_pos.mpr hr)).trans nX
  have hb : residualBase g ≤ (3*q+40)*X^4 := by
    have hTail := tail_bound q hr hn hrz hz
    have hf : residualBase g = Boot.finish v q n Z h+q := by
      unfold residualBase g guardLayout Boot.finish
      have hm : (Boot.layout v q n Z h (2^l)).mask=(Boot.layout v q n Z h 0).mask := rfl
      change (Boot.layout v q n Z h (2^l)).mask+q+Input.packets v n =
        (Boot.layout v q n Z h 0).mask+Input.packets v n+q
      rw [hm];omega
    rw [hf]
    exact (Nat.le_add_right _ (Gather.size r*r^2)).trans hTail
  have hc₀ : 2*Z*Z≤8*X^4 := calc
    _ ≤ (2*(2*(r*r)))*(2*(r*r)) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hz.le) hz.le
    _ = 8*r^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ r4
  have hc₁ : 2*Z≤4*X^2 := by
    change 2*2^h≤4*X^2
    omega
  have hum : 2*Z*imagePitch g q h ≤ 12*q*X^5 := calc
    _ = (2*Z*Z)*(g.packets*q)+(2*Z)*q := by unfold imagePitch Z rowWords;ring
    _ ≤ (8*X^4)*(X*q)+(4*X^2)*q :=
      Nat.add_le_add (Nat.mul_le_mul hc₀ (Nat.mul_le_mul_right _ hp)) (Nat.mul_le_mul_right _ hc₁)
    _ = 8*q*X^5+4*q*X^2 := by ring
    _ ≤ _ := by
      have hX := Nat.pow_le_pow_right Xpos (show 2≤5 by decide)
      have hm := Nat.mul_le_mul_left (4*q) hX
      exact (Nat.add_le_add_left hm (8*q*X^5)).trans
        (show 8*q*X^5+4*q*X^5≤12*q*X^5 from le_of_eq (by ring))
  have hx : X^4≤X^5 := Nat.pow_le_pow_right Xpos (by decide)
  change workAt g q h ≤ (15*q+40)*X^5
  change residualBase g+2*Z*imagePitch g q h ≤ _
  calc
    _ ≤ (3*q+40)*X^5+12*q*X^5 := Nat.add_le_add (hb.trans (Nat.mul_le_mul_left _ hx)) hum
    _ = _ := by ring

theorem work_coeff (q : ℕ) : 15*q+41≤2^(q+6) := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.pow_succ];omega

theorem residual_room (e : F ≃ Fin q) (P : Program) (expo c : ℕ)
    (hp : q+6+max c 5≤expo) (ha : a.admissible d)
    (hb : b=wordBits (Cold.factor P q d expo) n)
    (hrz : r*r≤2^h) (hz : 2^h<2*(r*r))
    (work : ℕ) (hw : work≤(n+2)^c) :
    let v := Setup.layout q r n
    let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
    ResidualRoom g b q h work := by
  let v := Setup.layout q r n
  let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
  have top := work_address_bound (q:=q) (l:=l) ha.1 ha.2.1 hrz hz
  have U := Cold.uniform e a P d expo ha.2.1 ha.2.2.1
  rw [←hb] at U
  have h2 : (n+2)^expo<2^b := by have := U.2.2.1;omega
  have e1 : (n+2)^5≤(n+2)^(max c 5) := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have e2 : (n+2)^c≤(n+2)^(max c 5) := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have eq : (15*q+40)*(n+2)^(max c 5)+(n+2)^(max c 5) = (15*q+41)*(n+2)^(max c 5) := by ring
  constructor
  change workAt g q h+work<2^b
  refine (calc
    _ ≤ (15*q+40)*(n+2)^(max c 5)+(n+2)^(max c 5) :=
      Nat.add_le_add (top.trans (Nat.mul_le_mul_left _ e1)) (hw.trans e2)
    _ = (15*q+41)*(n+2)^(max c 5) := eq
    _ ≤ (n+2)^(q+6)*(n+2)^(max c 5) :=
      Nat.mul_le_mul_right _ ((work_coeff q).trans (Nat.pow_le_pow_left (by omega) _))
    _ ≤ _ := by rw [←pow_add];exact Nat.pow_le_pow_right (by omega) hp).trans_lt h2

end WMI.Cost.ProfileDriver

