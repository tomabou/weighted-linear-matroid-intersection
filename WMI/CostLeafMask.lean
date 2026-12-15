import WMI.CostLeafBasis
import WMI.GXSupport
import WMI.PackedImage

/-! The actual one-hot packed row is converted to its live-position
support. At most 16 instructions per packet plus termination. No
per-lane work and no assumption on inactive input bits. -/
namespace WMI.Cost.Leaf.Mask
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.Cost.Merge (Frame Apart)
open WMI.GX.Net.Lane.Support (live from_field)

variable {b x p n k q L : ℕ} {s : State b}

def low (b c : ℕ) := word b (2^c-1)

theorem low_eval {c : ℕ} (hb : 0<b) (hc : c≤b) :
    Bin.eval .sub (Bin.eval .shl (word b 1) (word b c)) (word b 1) = low b c := by
  have ht : 1 < 2^b := by have : b < 2^b := Nat.lt_two_pow_self; omega
  have hc' : c < 2^b := hc.trans_lt Nat.lt_two_pow_self
  by_cases hd : c<b
  · rw [show Bin.eval .shl (word b 1) (word b c) = word b (2^c) by
      rw [Bin.eval,word_exact hc',word_exact ht,ite_eq_left hd,Nat.one_shiftLeft]]
    rw [wSub (Nat.pow_lt_pow_right (by decide) hd) (Nat.one_le_pow _ _ (by decide))]
    rfl
  · have he : c=b := by omega
    subst c
    rw [show Bin.eval .shl (word b 1) (word b b) = word b 0 by
      rw [Bin.eval,word_exact Nat.lt_two_pow_self,ite_eq_right (Nat.lt_irrefl _)]]
    rw [Bin.eval,word_exact (by omega : 0<2^b),word_exact ht,Nat.zero_add]
    rfl

theorem low_bit (i : Fin b) {j : ℕ} (hj : j≤b) :
    (low b j).val.testBit i.val=decide (i.val<j) := by
  have hp := Nat.pow_le_pow_right (show 0<2 by decide) hj
  have h' : 0 < 2^j := Nat.pow_pos (by decide)
  rw [low,word_exact (by omega),Nat.testBit_two_pow_sub_one]

def vreg : Cmd := .seq (.op (.alu .lt 200 197 196)) (.branch 200 (.op (.mov 201 197)) (.op (.mov 201 196)))
def write : List Op :=
  [.alu .shl 202 199 201,.alu .sub 202 202 199,.load 203 193,
   .alu .band 203 203 202,.alu .bxor 203 203 202,.store 194 203,
   .alu .add 193 193 198,.alu .add 194 194 199,.alu .sub 195 195 199,.alu .sub 197 197 201]
def step := Cmd.seq vreg (block write)
def code := Cmd.loop 195 step

structure Args (s : State b) (x p n k q L : ℕ) : Prop where
  ptr : s.reg 193 = word b x
  out : s.reg 194 = word b p
  count : s.reg 195 = word b k
  lanes : s.reg 196 = word b L
  remains : s.reg 197 = word b n
  span : s.reg 198 = word b q
  one : s.reg 199 = word b 1

structure Room (b x p n k q L : ℕ) : Prop where
  apart : Apart x (k*q) p k
  input : x+k*q<2^b
  output : p+k<2^b
  remain : n<2^b
  lane : L≤b
  stride : 0<q
  one : 1<2^b

theorem choose (A : Args s x p n k q L) (R : Room b x p n k q L) :
    ∃ t j, Exec vreg s j t ∧ j≤4 ∧ Args t x p n k q L ∧ t.mem=s.mem ∧
      t.reg 201 = word b (min L n) := by
  let u := (Op.alu .lt 200 197 196).exec s
  have hn := R.remain
  have hL := R.lane.trans_lt Nat.lt_two_pow_self
  have hw := R.one
  have cmp : u.reg 200 = word b (if n<L then 1 else 0) := by
    change Bin.eval .lt (s.reg 197) (s.reg 196) = _
    rw [A.remains,A.lanes,Bin.eval,word_exact hn,word_exact hL]
  by_cases hc : n<L
  · have hy : u.reg 200 ≠ word b 0 := by
      rw [cmp,ite_eq_left hc]
      exact wNonzero hw (by decide)
    refine ⟨_,4,.seq .op (.yes hy .op),by decide,
      ⟨A.ptr,A.out,A.count,A.lanes,A.remains,A.span,A.one⟩,rfl,?_⟩
    change s.reg 197 = _
    rw [A.remains,min_eq_right (by omega)]
  · have hz : u.reg 200 = word b 0 := by rw [cmp,ite_eq_right hc]
    refine ⟨_,3,.seq .op (.no hz .op),by decide,
      ⟨A.ptr,A.out,A.count,A.lanes,A.remains,A.span,A.one⟩,rfl,?_⟩
    change s.reg 196 = _
    rw [A.lanes,min_eq_left (by omega)]

theorem write_exec (A : Args s x p n (k+1) q L) (R : Room b x p n (k+1) q L)
    (hc : s.reg 201 = word b (min L n)) :
    let t := execute write s
    Args t (x+q) (p+1) (n-L) k q L ∧ Frame s t p 1 ∧
       t.mem (word b p) = live (s.mem (word b x)) (low b (min L n)) := by
  let t := execute write s
  have hv : min L n≤L := min_le_left _ _
  have hvc : min L n≤n := min_le_right _ _
  have h := R.input
  have hr := R.remain
  have ho := R.output
  have hL := R.lane
  have hb : 0<b := by by_contra! hb;have := R.one;simp [show b=0 by omega] at this
  have mask : Bin.eval .sub (Bin.eval .shl (s.reg 199) (s.reg 201)) (s.reg 199) = low b (min L n) := by
    rw [A.one,hc,low_eval hb (hv.trans hL)]
  have hmem : t.mem = (s.write (word b p)
      (live (s.mem (word b x)) (low b (min L n)))).mem := by
    change (s.write (s.reg 194) (live (s.mem (s.reg 193))
      (Bin.eval .sub (Bin.eval .shl (s.reg 199) (s.reg 201)) (s.reg 199)))).mem = _
    rw [mask,A.out,A.ptr]
  refine ⟨⟨?_,?_,?_,A.lanes,?_,A.span,A.one⟩,?_,?_⟩
  · change Bin.eval .add (s.reg 193) (s.reg 198) = _
    rw [A.ptr,A.span,wAdd]
  · change Bin.eval .add (s.reg 194) (s.reg 199) = _
    rw [A.out,A.one,wAdd]
  · change Bin.eval .sub (s.reg 195) (s.reg 199) = _
    rw [A.count,A.one,wSub (by omega) (by omega)]
    rfl
  · change Bin.eval .sub (s.reg 197) (s.reg 201) = _
    rw [A.remains,hc,wSub hr hvc]
    congr 1
    omega
  · intro z hz
    rw [hmem,State.write_ne]
    intro hf
    rw [hf,word_exact (by omega)] at hz
    omega
  · rw [hmem,State.write_eq]

theorem Room.shift (R : Room b x p n (k+1) q L) :
    Room b (x+q) (p+1) (n-L) k q L := by
  obtain ⟨H,hin,hout,hr,hL,hq,hb⟩ := R
  unfold Apart at H
  rw [Nat.succ_mul] at H hin
  refine ⟨?_,by omega,by omega,by omega,hL,hq,hb⟩
  unfold Apart
  omega

theorem execute_masks (A : Args s x p n k q L) (R : Room b x p n k q L) :
    ∃ t j, Exec code s j t ∧ j≤16*k+1 ∧ Frame s t p k ∧
      ∀ i<k, t.mem (word b (p+i)) =
        live (s.mem (word b (x+i*q))) (low b (min L (n-i*L))) := by
  induction k generalizing s x p n with
  | zero => exact ⟨s,1,.stop A.count,by omega,fun _ _ => rfl,fun i h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    have hf := R.output
    have hw : s.reg 195 ≠ word b 0 := A.count ▸ wNonzero (by omega) (by omega)
    obtain ⟨u,j,hj,hJ,Au,hm,hv⟩ := choose A R
    let v := execute write u
    obtain ⟨Av,hvF,hvW⟩ := write_exec Au R hv
    obtain ⟨t,i,ht,hi,hF,hW⟩ := ih Av R.shift
    refine ⟨t,_,.more hw (.seq hj (block_exec write u)) ht,by simp [write];omega,?_,?_⟩
    · intro z hz
      exact (hF z (by omega)).trans ((hvF z (by omega)).trans (congrFun hm z))
    · intro j hJ'
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero,Nat.sub_zero]
        rw [hF _ (.inl (by rw [word_exact (by omega)];omega)),hvW,hm]
      | succ j =>
        rw [show p+j.succ=p+1+j by omega,hW j (by omega)]
        have idx : x+q+j*q=x+j.succ*q := by rw [Nat.succ_mul];omega
        have idx' : j.succ*L=j*L+L := Nat.succ_mul _ _
        rw [idx,idx',Nat.sub_sub,Nat.add_comm (j*L)]
        rw [hvF _ (by
          have hx := R.input
          have ha := R.apart
          have hlt : j.succ*q < (k+1)*q :=
            Nat.mul_lt_mul_of_pos_right (by omega) R.stride
          rw [word_exact (by omega)]
          unfold Apart at ha
          omega),hm]

end WMI.Cost.Leaf.Mask

