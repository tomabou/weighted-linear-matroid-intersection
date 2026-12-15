import WMI.PivotPlaneCell
import WMI.TensorRow

/-! Native pointwise arithmetic on a line of packed field packets.
The two input lines are read-only and can overlap each other. Output
is disjoint, so no extra per-packet copy is needed. -/
namespace WMI.Cost.ProfileDriver.Tile
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.TensorPrune.Row (Frame preserve)
variable {F : Type} {b q l r out k : ℕ} {s : State b}

def load : List Op := [.mov 0 90,.mov 1 91,.mov 2 92]
def tick : List Op :=
  [.alu .add 90 90 88,.alu .add 91 91 88,.alu .add 92 92 88,.alu .sub 93 93 89]
def body (e : F ≃ Fin q) (f : F → F → F) : Cmd :=
  .seq (block load) (.seq (block (Packed.code (Image.codec e) f)) (block tick))
def line (e : F ≃ Fin q) (f : F → F → F) : Cmd := .loop 93 (body e f)
def lineTicks (e : F ≃ Fin q) (k : ℕ) := 1+(9+Tape.cost (Image.codec e))*k

structure Args (s : State b) (l r out k q : ℕ) : Prop where
  left : s.reg 90=word b l
  right : s.reg 91=word b r
  out : s.reg 92=word b out
  count : s.reg 93=word b k
  q : s.reg 88=word b q
  one : s.reg 89=word b 1

structure Room (b q l r out k : ℕ) : Prop where
  leftFits : l+k*q≤2^b
  rightFits : r+k*q≤2^b
  outFits : out+k*q≤2^b
  leftAway : l+k*q≤out ∨ out+k*q≤l
  rightAway : r+k*q≤out ∨ out+k*q≤r
  countFits : k<2^b

private theorem distinct (e : F ≃ Fin q) {x y : ℕ} (hx : x+q≤2^b) (hy : y+q≤2^b)
    (ha : x+q≤y ∨ y+q≤x) (z w : F) :
    slot (Image.codec e) (word b x) z ≠ slot (Image.codec e) (word b y) w := by
  intro h
  have hv := congrArg Fin.val h
  have hz := (e z).isLt
  have hw := (e w).isLt
  change (Bin.eval .add (word b x) (word b (e z).val)).val =
    (Bin.eval .add (word b y) (word b (e w).val)).val at hv
  rw [wAdd,wAdd,word_exact (by omega),word_exact (by omega)] at hv
  omega

theorem line_exec [Semiring F] (e : F ≃ Fin q) (f : F → F → F)
    (A : Args s l r out k q) (R : Room b q l r out k) :
    ∃ t, Exec (line e f) s (lineTicks e k) t ∧ Frame s t out (k*q) ∧
      ∀ j<k, ∀ lane : Fin b, ∀ a c : F,
        Enc (Image.codec e) s (word b (l+j*q)) lane a →
        Enc (Image.codec e) s (word b (r+j*q)) lane c →
        Enc (Image.codec e) t (word b (out+j*q)) lane (f a c) := by
  induction k generalizing s l r out with
  | zero =>
    exact ⟨s,by simpa [line,lineTicks] using (.stop A.count : Exec (.loop 93 _) s 1 s),
      fun _ _ => rfl,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    let c := Image.codec e
    have hl := R.leftFits
    have hr := R.rightFits
    have ho := R.outFits
    have ha := R.leftAway
    have hb := R.rightAway
    simp only [Nat.succ_mul] at hl hr ho ha hb
    let u := execute load s
    have U : ABI c u (word b l) (word b r) (word b out) :=
      ⟨A.left,A.right,A.out,by
        intro a d E
        have hv := congrArg Fin.val E
        have h₀ := (e a).isLt
        have h₁ := (e d).isLt
        change (Bin.eval .add (word b out) (word b (e a).val)).val =
          (Bin.eval .add (word b out) (word b (e d).val)).val at hv
        rw [wAdd,wAdd,word_exact (by omega),word_exact (by omega)] at hv
        exact e.injective (Fin.ext (by omega)),
        distinct e (by omega) (by omega) (by omega),
        distinct e (by omega) (by omega) (by omega)⟩
    obtain ⟨he,_,hF,hh⟩ := Packed.run f U
    let v := execute (Packed.code c f) u
    let w := execute tick v
    have keep (z : Reg) (hz : 6≤z.val) : v.reg z=u.reg z :=
      Rows.saved he z (WMI.PivotCache.PlaneCell.packed_saves c f z hz)
    have vF : Frame s v out q := by
      intro j hj
      change v.mem j=u.mem j
      apply hF j
      intro x hx
      have hs := (e x).isLt
      change j = Bin.eval .add (word b out) (word b (e x).val) at hx
      rw [wAdd] at hx
      rw [hx,word_exact (by omega)] at hj
      omega
    have W : Args w (l+q) (r+q) (out+q) k q := by
      have qv := (keep 88 (by decide)).trans A.q
      have ov := (keep 89 (by decide)).trans A.one
      refine ⟨?_,?_,?_,?_,qv,ov⟩
      · change Bin.eval .add (v.reg 90) (v.reg 88) = _
        rw [qv,(keep 90 (by decide)).trans A.left,wAdd]
      · change Bin.eval .add (v.reg 91) (v.reg 88) = _
        rw [qv,(keep 91 (by decide)).trans A.right,wAdd]
      · change Bin.eval .add (v.reg 92) (v.reg 88) = _
        rw [qv,(keep 92 (by decide)).trans A.out,wAdd]
      · change Bin.eval .sub (v.reg 93) (v.reg 89) = _
        rw [ov,(keep 93 (by decide)).trans A.count,wSub R.countFits (show 1≤k+1 by omega)];rfl
    obtain ⟨t,ht,tf,tout⟩ := ih W ⟨by omega,by omega,by omega,by omega,by omega,
      Nat.lt_trans (Nat.lt_succ_self _) R.countFits⟩
    refine ⟨t,?_,?_,?_⟩
    · rw [show lineTicks e (k+1)=1+(load.length+(Tape.cost c+tick.length))+1+lineTicks e k by
        simp [lineTicks,load,tick,c,Nat.mul_succ];omega]
      exact .more (A.count ▸ wNonzero R.countFits (by omega))
        (.seq (block_exec load s) (.seq he (block_exec tick _))) ht
    · intro z hz
      simp only [Nat.succ_mul] at hz
      exact (tf z (by omega)).trans (vF z (by omega))
    · intro j hj lane x y hx hy
      by_cases hz : j=0
      · subst j
        simp only [Nat.zero_mul,Nat.add_zero] at hx hy ⊢
        exact (preserve e (by omega) (.inl (by omega)) tf _ _).mpr (hh lane x y hx hy)
      · have hJ : (j-1)<k := by omega
        have off : j*q=q+(j-1)*q := by
          conv_lhs => rw [show j=j-1+1 by omega]
          simp only [Nat.add_mul,Nat.one_mul]
          omega
        have upto := Nat.mul_le_mul_right q (show j≤k by omega)
        have qj := Nat.mul_le_mul_right q (show 1≤j by omega)
        rw [Nat.one_mul] at qj
        have hx' := (preserve e (by omega) (by omega) vF lane x).mpr hx
        have hy' := (preserve e (by omega) (by omega) vF lane y).mpr hy
        rw [off,←Nat.add_assoc] at hx' hy' ⊢
        exact tout (j-1) hJ lane x y hx' hy'

theorem line_saved (e : F ≃ Fin q) (f : F → F → F) (z : Reg)
    (h : 6≤z.val ∧ (z.val<90 ∨ 93<z.val)) : Rows.saves z (line e f)=true := by
  have ne (r : Reg) (hr : r.val<6 ∨ 90≤r.val ∧ r.val≤93) : z≠r :=
    fun he => by rw [he] at h;omega
  simp [line,body,load,tick,block,Rows.saves,Rows.silent,
    WMI.PivotCache.PlaneCell.packed_saves _ _ z h.1,
    ne 0 (by decide),ne 1 (by decide),ne 2 (by decide),ne 90 (by decide),ne 91 (by decide),
    ne 92 (by decide),ne 93 (by decide)]

end WMI.Cost.ProfileDriver.Tile

