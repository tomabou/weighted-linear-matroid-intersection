import WMI.StepTranspose
import WMI.PivotGather

/-! Gather one strided plane of a tile, transpose it at unit stride, and
scatter the transposed plane to its strided destination. No scalar entry
expansion or lane-wise copies occur. -/
namespace WMI.StepTranspose.Transfer
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.PivotCache

variable {b H p d w ss ds : ℕ} {s t : State b}

def inArgs : List Op :=
  [.mov 180 32,.mov 181 34,.mov 182 35,.lit 183 1,.mov 184 37,.lit 185 1,.lit 186 1]
def tileArgs : List Op := [.mov 40 34,.lit 41 1,.mov 42 37,.mov 43 38]
def outArgs : List Op :=
  [.mov 180 34,.mov 181 33,.lit 182 1,.mov 183 36,.mov 184 37,.lit 185 1,.lit 186 1]

def code : Cmd :=
  .seq (block inArgs) (.seq Gather.copy (.seq (block tileArgs) (.seq tile
    (.seq (block outArgs) Gather.copy))))

structure Args (s : State b) (p d w ss ds H : ℕ) : Prop where
  src : s.reg 32 = word b p
  dst : s.reg 33 = word b d
  work : s.reg 34 = word b w
  srcStride : s.reg 35 = word b ss
  dstStride : s.reg 36 = word b ds
  size : s.reg 37 = word b (2^H)
  depth : s.reg 38 = word b H

structure Room (b p d w ss ds L : ℕ) : Prop where
  src : TileRoom b p ss L
  dst : TileRoom b d ds L
  work : TileRoom b w 1 L
  apartSrc : p+L*ss≤w ∨ w+L≤p
  apartDst : d+L*ds≤w ∨ w+L≤d

private theorem fitOne {b p ss L i : ℕ} (R : TileRoom b p ss L) (hi : i<L) :
    p+i*ss+1≤p+L*ss := by
  have h := Nat.mul_le_mul_right ss (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  have := R.stridePos
  omega

theorem Room.input (hl : 0<L) (R : Room b p d w ss ds L) : Gather.Room b p w ss 1 L 1 := by
  refine ⟨fun j hj => (fitOne R.src hj).trans R.src.fit,
    fun j hj => (fitOne R.work hj).trans R.work.fit,
    R.src.lanes.trans_lt Nat.lt_two_pow_self,
    (show 1≤b from (show 0<L from hl).trans_le R.src.lanes).trans_lt Nat.lt_two_pow_self,
    R.src.stridePos,by decide,?_⟩
  intro i hi j hj
  have h₀ := fitOne R.src hi
  have h₁ := fitOne R.work hj
  simp only [Nat.mul_one] at h₁ ⊢
  have h₂ := R.apartSrc
  omega

theorem Room.output (hl : 0<L) (R : Room b p d w ss ds L) : Gather.Room b w d 1 ds L 1 := by
  refine ⟨fun j hj => (fitOne R.work hj).trans R.work.fit,
    fun j hj => (fitOne R.dst hj).trans R.dst.fit,
    R.src.lanes.trans_lt Nat.lt_two_pow_self,
    (show 1≤b from (show 0<L from hl).trans_le R.src.lanes).trans_lt Nat.lt_two_pow_self,
    by decide,R.dst.stridePos,?_⟩
  intro i hi j hj
  have h₀ := fitOne R.dst hj
  have h₁ := fitOne R.work hi
  simp only [Nat.mul_one] at h₁ ⊢
  have h₂ := R.apartDst
  omega

private theorem copy_keep {n : ℕ} (ex : Exec Gather.copy s n t)
    (z : Reg) (h : z.val<39) : t.reg z=s.reg z :=
  Gather.copy_framed z (Or.inr (Or.inl (by omega))) ex

private theorem copy_frame {p st n : ℕ} (R : TileRoom b p st n)
    (fr : Gather.RectFrame s t p st n 1) : TileFrame s t p st n := by
  intro a ha
  apply fr a
  intro r hr
  have neq : a.val ≠ p+r*st := fun e => ha r hr (Fin.ext (by unfold addr; rwa [word_exact (R.valid hr)]))
  omega

def Bound (L H : ℕ) := 20+32*L+tileBound L H

theorem exec (A : Args s p d w ss ds H) (R : Room b p d w ss ds (2^H)) :
    ∃ t ticks, Exec code s ticks t ∧ ticks ≤ Bound (2^H) H ∧
      (∀ r < 2^H, ∀ j < 2^H, read t d ds r j = read s p ss j r) ∧
      (∀ a : Word b, (∀ j < 2^H, a ≠ addr b w 1 j) →
        (∀ j < 2^H, a ≠ addr b d ds j) → t.mem a = s.mem a) := by
  let s₀ := execute inArgs s
  have IA : Gather.Ready s₀ p w ss 1 (2^H) 1 := ⟨A.src,A.work,A.srcStride,rfl,A.size,rfl,rfl⟩
  obtain ⟨s₁,copyIn,frIn,imageIn⟩ := Gather.copy_exec IA (Room.input (Nat.two_pow_pos H) R)
  have keep (z : Reg) (h : z.val<39) : s₁.reg z=s.reg z :=
    (copy_keep copyIn z h).trans (by
      have ne (j : Reg) (g : 180≤j.val) : z≠j := by intro e; subst j; omega
      apply Rows.saved (block_exec inArgs s)
      simp [inArgs,block,Rows.saves,Rows.silent,ne 180 (by decide),ne 181 (by decide),ne 182 (by decide),
        ne 183 (by decide),ne 184 (by decide),ne 185 (by decide),ne 186 (by decide)])
  let s₂ := execute tileArgs s₁
  have TA : TileArgs s₂ w 1 H :=
    ⟨(keep 34 (by decide)).trans A.work,rfl,(keep 37 (by decide)).trans A.size,
      (keep 38 (by decide)).trans A.depth⟩
  obtain ⟨s₃,k,tr,charge,view,frTile⟩ := tile_exec R.work TA
  have keep' (z : Reg) (h : z.val<39) : s₃.reg z=s.reg z := by
    refine (Rows.saved tr z (tile_saves z (Or.inl (by omega)))).trans ?_
    have ne (j : Reg) (g : 40≤j.val) : z≠j := by intro e; subst j; omega
    refine (Rows.saved (block_exec tileArgs s₁) z ?_).trans (keep z h)
    simp [tileArgs,block,Rows.saves,Rows.silent,ne 40 (by decide),ne 41 (by decide),
      ne 42 (by decide),ne 43 (by decide)]
  let s₄ := execute outArgs s₃
  have OA : Gather.Ready s₄ w d 1 ds (2^H) 1 :=
    ⟨(keep' 34 (by decide)).trans A.work,(keep' 33 (by decide)).trans A.dst,rfl,
      (keep' 36 (by decide)).trans A.dstStride,(keep' 37 (by decide)).trans A.size,rfl,rfl⟩
  obtain ⟨t,copyOut,frOut,imageOut⟩ := Gather.copy_exec OA (Room.output (Nat.two_pow_pos H) R)
  refine ⟨t,_,.seq (block_exec _ _) (.seq copyIn (.seq (block_exec _ _) (.seq tr
    (.seq (block_exec _ _) copyOut)))),?_,?_,?_⟩
  · unfold Bound Gather.ticks
    simp only [inArgs,tileArgs,outArgs,List.length_cons,List.length_nil]
    omega
  · intro r hr j hj
    have h₁ := imageOut r hr 0 (by decide)
    have h₂ := imageIn j hj 0 (by decide)
    change t.mem (word b (d+r*ds+0)) = s₃.mem (word b (w+r*1+0)) at h₁
    change s₂.mem (word b (w+j*1+0)) = s.mem (word b (p+j*ss+0)) at h₂
    unfold read
    rw [addr,← Nat.add_zero (d+r*ds),h₁]
    have h := view r hr j hj
    unfold read addr at h
    simp only [Nat.add_zero] at h₁ h₂ ⊢
    rw [h,h₂]
    rfl
  · intro a hw hd
    have u := copy_frame R.dst frOut a hd
    have v := frTile a hw
    have r := copy_frame R.work frIn a hw
    exact u.trans (v.trans r)

end WMI.StepTranspose.Transfer
