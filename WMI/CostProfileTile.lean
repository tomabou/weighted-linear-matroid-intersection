import WMI.CostProfileTileLine

/-! Pointwise arithmetic on two separate, strided packed rectangles.
The written footprint is the precise union of destination packets,
not the padded rows between them. -/
namespace WMI.Cost.ProfileDriver.Tile
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.TensorPrune.Row (Frame preserve)
variable {F : Type} {b q l r out rows cols ls rs ds k : ℕ} {s t : State b}

def rowInit : List Op := [.mov 90 80,.mov 91 81,.mov 92 82,.mov 93 87]
def rowTick : List Op :=
  [.alu .add 80 80 83,.alu .add 81 81 84,.alu .add 82 82 85,.alu .sub 86 86 89]
def rowBody (e : F ≃ Fin q) (f : F → F → F) :=
  Cmd.seq (block rowInit) (.seq (line e f) (block rowTick))
def rect (e : F ≃ Fin q) (f : F → F → F) := Cmd.loop 86 (rowBody e f)
def rectTicks (e : F ≃ Fin q) (rows cols : ℕ) := 1+(10+lineTicks e cols)*rows

structure RectArgs (s : State b) (l r out rows cols ls rs ds q : ℕ) : Prop where
  left : s.reg 80=word b l
  right : s.reg 81=word b r
  out : s.reg 82=word b out
  lStride : s.reg 83=word b ls
  rStride : s.reg 84=word b rs
  dStride : s.reg 85=word b ds
  rows : s.reg 86=word b rows
  cols : s.reg 87=word b cols
  q : s.reg 88=word b q
  one : s.reg 89=word b 1

structure RectRoom (b q l r out rows cols ls rs ds : ℕ) : Prop where
  leftFits : l+rows*ls≤2^b
  rightFits : r+rows*rs≤2^b
  outFits : out+rows*ds≤2^b
  leftAway : l+rows*ls≤out ∨ out+rows*ds≤l
  rightAway : r+rows*rs≤out ∨ out+rows*ds≤r
  leftWidth : cols*q≤ls
  rightWidth : cols*q≤rs
  outWidth : cols*q≤ds
  countFits : cols<2^b
  rowsFit : rows<2^b

def RectFrame (s t : State b) (out rows cols ds q : ℕ) : Prop :=
  ∀ a : Word b, (∀ j<rows, a.val<out+j*ds ∨ out+j*ds+cols*q≤a.val) → t.mem a=s.mem a

theorem RectFrame.coarse (C : RectFrame s t out rows cols ds q) (hw : cols*q≤ds) :
    Frame s t out (rows*ds) := by
  intro a ha
  apply C a
  intro j hj
  have hm := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hm
  omega

theorem rect_exec [Semiring F] (e : F ≃ Fin q) (f : F → F → F)
    (A : RectArgs s l r out rows cols ls rs ds q) (R : RectRoom b q l r out rows cols ls rs ds) :
    ∃ t, Exec (rect e f) s (rectTicks e rows cols) t ∧ RectFrame s t out rows cols ds q ∧
      ∀ i<rows, ∀ j<cols, ∀ lane : Fin b, ∀ x y : F,
        Enc (Image.codec e) s (word b (l+i*ls+j*q)) lane x →
        Enc (Image.codec e) s (word b (r+i*rs+j*q)) lane y →
        Enc (Image.codec e) t (word b (out+i*ds+j*q)) lane (f x y) := by
  induction rows generalizing s l r out with
  | zero =>
    exact ⟨s,by simpa [rectTicks,rect] using (.stop A.rows : Exec (.loop 86 _) s 1 s),
      fun _ _ => rfl,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    let v := execute rowInit s
    have Av : Args v l r out cols q := ⟨A.left,A.right,A.out,A.cols,A.q,A.one⟩
    have hl := R.leftFits
    have hr := R.rightFits
    have hd := R.outFits
    have hA := R.leftAway
    have hB := R.rightAway
    have hwL := R.leftWidth
    have hwR := R.rightWidth
    have hwD := R.outWidth
    simp only [Nat.succ_mul] at hl hr hd hA hB
    have G : Room b q l r out cols :=
      ⟨by omega,by omega,by omega,by omega,by omega,R.countFits⟩
    obtain ⟨u,hu,uF,hU⟩ := line_exec e f Av G
    let w := execute rowTick u
    have keep (r : Reg) (hz : 80≤r.val ∧ r.val≤89) : u.reg r=s.reg r := by
      have ne (a : Reg) (ha : 90≤a.val) : r≠a := fun e => by rw [e] at hz;omega
      have H : v.reg r=s.reg r := by
        simp [v,rowInit,Op.exec,State.put,ne 90 (by decide),ne 91 (by decide),ne 92 (by decide),ne 93 (by decide)]
      exact (Rows.saved hu r (line_saved e f r ⟨by omega,.inl (by omega)⟩)).trans H
    have one := (keep 89 (by decide)).trans A.one
    have W : RectArgs w (l+ls) (r+rs) (out+ds) k cols ls rs ds q :=
      ⟨by
          change Bin.eval .add (u.reg 80) (u.reg 83) = word b (l+ls)
          rw [keep 80 (by decide),keep 83 (by decide),A.left,A.lStride,wAdd],
        by
          change Bin.eval .add (u.reg 81) (u.reg 84) = word b (r+rs)
          rw [keep 81 (by decide),keep 84 (by decide),A.right,A.rStride,wAdd],
        by
          change Bin.eval .add (u.reg 82) (u.reg 85) = word b (out+ds)
          rw [keep 82 (by decide),keep 85 (by decide),A.out,A.dStride,wAdd],
        (keep 83 (by decide)).trans A.lStride,(keep 84 (by decide)).trans A.rStride,
        (keep 85 (by decide)).trans A.dStride,by
          change Bin.eval .sub (u.reg 86) (u.reg 89)=_
          rw [keep 86 (by decide),A.rows,one,wSub R.rowsFit (show 1≤k+1 by omega)]
          rfl,
        (keep 87 (by decide)).trans A.cols,(keep 88 (by decide)).trans A.q,one⟩
    have RW : RectRoom b q (l+ls) (r+rs) (out+ds) k cols ls rs ds :=
      ⟨by omega,by omega,by omega,by omega,by omega,hwL,hwR,hwD,R.countFits,
        (Nat.lt_succ_self _).trans R.rowsFit⟩
    obtain ⟨t,ht,tf,tout⟩ := ih W RW
    refine ⟨t,?_,?_,?_⟩
    · rw [show rectTicks e (k+1) cols=1+(rowInit.length+(lineTicks e cols+rowTick.length))+1+rectTicks e k cols by
       simp [rectTicks,rowInit,rowTick,Nat.mul_succ];omega]
      exact .more (A.rows ▸ wNonzero R.rowsFit (by omega))
        (.seq (block_exec rowInit s) (.seq hu (block_exec rowTick _))) ht
    · intro a ha
      have step : ∀ j<k, a.val<out+ds+j*ds ∨ out+ds+j*ds+cols*q≤a.val := by
        intro j hj
        rw [show out+ds+j*ds=out+j.succ*ds by rw [Nat.succ_mul];omega]
        exact ha j.succ (by omega)
      have hdf := ha 0 (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at hdf
      exact (tf a step).trans (uF a hdf)
    · intro i hi j hj lane x y hx hy
      by_cases e0 : i=0
      · subst i
        simp only [Nat.zero_mul,Nat.add_zero] at hx hy ⊢
        have jm := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at jm
        have rfit : out+j*q+q≤2^b := by omega
        exact (preserve e rfit (.inl (by omega)) (tf.coarse hwD) lane _).mpr (hU j hj lane x y hx hy)
      · obtain ⟨i',rfl⟩ := Nat.exists_eq_succ_of_ne_zero e0
        have hm : i'+1≤k := by omega
        have hL := Nat.mul_le_mul_right ls (show i'.succ+1≤k+1 by omega)
        have hR := Nat.mul_le_mul_right rs (show i'.succ+1≤k+1 by omega)
        simp only [Nat.succ_mul] at hL hR
        have hjm := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at hjm
        rw [Nat.succ_mul] at hx hy ⊢
        have hx' := (preserve e (by omega) (by omega) uF lane x).mpr hx
        have hy' := (preserve e (by omega) (by omega) uF lane y).mpr hy
        rw [show l+(i'*ls+ls)+j*q=l+ls+i'*ls+j*q by omega] at hx'
        rw [show r+(i'*rs+rs)+j*q=r+rs+i'*rs+j*q by omega] at hy'
        rw [show out+(i'*ds+ds)+j*q=out+ds+i'*ds+j*q by omega]
        exact tout i' (by omega) j hj lane x y hx' hy'

theorem rect_saved (e : F ≃ Fin q) (f : F → F → F) (z : Reg) (h : 93<z.val) :
    Rows.saves z (rect e f) = true := by
  have ne (r : Reg) (hr : r.val≤93) : z≠r := fun he => by rw [he] at h;omega
  simp [rect,rowBody,rowInit,rowTick,block,Rows.saves,Rows.silent,
    line_saved e f z (by omega),ne 80 (by decide),ne 81 (by decide),ne 82 (by decide),
    ne 86 (by decide),ne 90 (by decide),ne 91 (by decide),ne 92 (by decide),ne 93 (by decide)]

end WMI.Cost.ProfileDriver.Tile

