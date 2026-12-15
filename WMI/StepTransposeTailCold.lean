import WMI.StepTransposeTail

/-! Derive the tail-row ABI from the same unpadded dimensions as the
all-plane transpose. Width zero skips all accesses. -/
namespace WMI.StepTranspose.TailRows
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache

variable {F : Type} [Zero F] {b q H z y p d w : ℕ} {e : F ≃ Fin q} {s t : State b}

def last (z H : ℕ) := (z-1)/(2^H)
def valid (z H : ℕ) := (z-1)%(2^H)+1

theorem parts_last (hz : 0<z) : Rows.parts z (2^H) = last z H+1 := by
  unfold Rows.parts last
  rw [show z+2^H-1=(z-1)+2^H by have := Nat.two_pow_pos H;omega,
    Nat.add_div_right _ (Nat.two_pow_pos H)]

def prepare : List Op :=
  [.lit 234 1,
   .alu .sub 236 8 234,.alu .sub 237 16 234,.alu .band 240 236 237,.alu .add 240 240 234,
   .alu .shr 238 236 17,.alu .mul 239 238 13,.alu .add 239 7 239,
   .alu .add 238 238 234,.alu .mul 233 238 13,.mov 232 9,.mov 241 16]

def cold (e : F ≃ Fin q) := Cmd.branch 8 (Cmd.seq (block prepare) (code e)) Cmd.skip

theorem cold_ready (A : Planes.Args s p d w q H z y) (R : Planes.Room b q p d w H z y)
    (hz : 0<z) :
    let t := execute prepare s
    Args t (d+last z H*q) (Rows.stride z q (2^H)) y (valid z H) (2^H) ∧
      Room b q (d+last z H*q) (Rows.stride z q (2^H)) y (valid z H) (2^H) := by
  intro t
  have hL := Nat.two_pow_pos H
  have bz : z<2^b := (Nat.le_add_right _ _).trans_lt R.xyz
  have by' : y<2^b := (Nat.le_add_right _ _).trans_lt R.xyy
  have wL : 2^H<2^b := R.lanes.trans_lt Nat.lt_two_pow_self
  have hH : H<b := Nat.lt_two_pow_self.trans_le R.lanes
  have wH : H<2^b := hH.trans Nat.lt_two_pow_self
  have zm : z-1<2^b := (Nat.sub_le _ _).trans_lt bz
  have lm : 2^H-1<2^b := (Nat.sub_le _ _).trans_lt wL
  have zz : t.reg 236=word b (z-1) := by
    change Bin.eval .sub (s.reg 8) (word b 1) = _
    rw [A.rows,wSub bz hz]
  have ll : t.reg 237=word b (2^H-1) := by
    change Bin.eval .sub (s.reg 16) (word b 1) = _
    rw [A.size,wSub wL hL]
  have ix : Bin.eval .shr (t.reg 236) (s.reg 17)=word b (last z H) := by
    rw [zz,A.depth]
    change (if (word b H).val < b then word b ((word b (z-1)).val >>> (word b H).val) else word b 0) = _
    rw [word_exact wH,word_exact zm,ite_eq_left hH,Nat.shiftRight_eq_div_pow]
    rfl
  have V : t.reg 240=word b (valid z H) := by
    rw [valid]
    change Bin.eval .add (Bin.eval .band (t.reg 236) (t.reg 237)) (word b 1) = _
    rw [zz,ll]
    have eq : Bin.eval .band (word b (z-1)) (word b (2^H-1)) = word b ((z-1)%2^H) := by
      change word b ((word b (z-1)).val &&& (word b (2^H-1)).val) = _
      rw [word_exact zm,word_exact lm,Nat.and_two_pow_sub_one_eq_mod]
    rw [eq,wAdd]
  have ptr : t.reg 239=word b (d+last z H*q) := by
    change Bin.eval .add (s.reg 7) (Bin.eval .mul
      (Bin.eval .shr (t.reg 236) (s.reg 17)) (s.reg 13)) = _
    rw [A.dst,A.planes,ix,wMul,wAdd]
  have st : t.reg 233=word b (Rows.stride z q (2^H)) := by
    change Bin.eval .mul (Bin.eval .add (Bin.eval .shr (t.reg 236) (s.reg 17)) (word b 1))
      (s.reg 13) = _
    rw [A.planes,ix,wAdd,wMul,Rows.stride,parts_last hz]
  have ny := Rect.cover y _ hL
  have fy := R.fitDst
  change Rect.endOf d q (2^H) (Rows.parts y (2^H)) (Rows.parts z (2^H))+q≤2^b at fy
  have a := Nat.mul_le_mul_right (Rows.stride z q (2^H)) ny
  have sk : last z H*q+q=Rows.stride z q (2^H) := by rw [Rows.stride,parts_last hz,Nat.succ_mul]
  have bb : d+(Rows.parts y (2^H)*2^H)*(Rows.stride z q (2^H))+
      Rows.stride z q (2^H)+q≤2^b := by
    unfold Rect.endOf at fy
    rw [Nat.succ_mul] at fy
    simpa only [Rows.stride,Nat.add_assoc] using fy
  refine ⟨⟨⟨ptr,V,A.size⟩,st,A.cols,rfl⟩,⟨by omega,by omega,by',
      Nat.succ_le_of_lt (Nat.mod_lt _ hL),R.lanes,hL⟩⟩

theorem cold_exec (A : Planes.Args s p d w q H z y) (R : Planes.Room b q p d w H z y) :
    ∃ t n, Exec (cold e) s n t ∧ n≤15+(13+6*q)*y ∧
      ((z=0 ∧ t.mem=s.mem) ∨
        (0<z ∧ Gather.RectFrame s t (d+last z H*q) (Rows.stride z q (2^H)) y q ∧
          TailView e s t (d+last z H*q) (Rows.stride z q (2^H)) y (valid z H) (2^H))) := by
  by_cases hz : z=0
  · exact ⟨s,1,.no (by rw [A.rows,hz]) .skip,by omega,.inl ⟨hz,rfl⟩⟩
  have hr : 0<z := by omega
  obtain ⟨args,room⟩ := cold_ready A R hr
  obtain ⟨t,run,frame,view⟩ := exec (e:=e) args room
  have b : s.reg 8 ≠ word b 0 := by
    rw [A.rows]
    exact wNonzero ((Nat.le_add_right _ _).trans_lt R.xyz) hr
  exact ⟨t,_,.yes b (.seq (block_exec _ _) run),by simp [prepare,ticks];omega,
    .inr ⟨hr,frame,view⟩⟩

end WMI.StepTranspose.TailRows
