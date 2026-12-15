import WMI.StepTransposeGrid
import WMI.StepTransposeBound

/-! Full rectangle transpose for one selected plane in row-major packets.
Physical row stride is the number of packets times q. Each packet plane is
moved as a word; the loops never iterate over scalar entries. -/
namespace WMI.StepTranspose.Rect
open WMI.RAM WMI.Packed WMI.Packed.Walk
open Stripe (srcAt)
open Grid (tileAddr)

variable {b q H Z Y L p d w : ℕ} {s t : State b}

def endOf (p q L Z Y : ℕ) := p+(Z*L+1)*(Y*q)
def slot (b p q Y r j : ℕ) := word b (p+(r*Y+j)*q)

structure Room (b q p d w L Z Y : ℕ) : Prop where
  qPos : 0 < q
  size : L ≤ b
  fitSrc : endOf p q L Z Y ≤ 2^b
  fitDst : endOf d q L Y Z ≤ 2^b
  fitWork : w+L ≤ 2^b
  countZ : Z < 2^b
  countY : Y < 2^b
  banks : endOf p q L Z Y ≤ d ∨ endOf d q L Y Z ≤ p
  srcWork : endOf p q L Z Y ≤ w ∨ w+L ≤ p
  dstWork : endOf d q L Y Z ≤ w ∨ w+L ≤ d

private theorem site_end {i j I J : ℕ} (hi : i<I) (hj : j<J) :
    tileAddr p (L*(J*q)) q i j + L*(J*q) ≤ endOf p q L I J := by
  have a : (i+1)*L ≤ I*L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)
  have b := Nat.mul_le_mul_right (J*q) a
  have c := Nat.mul_le_mul_right q hj.le
  unfold tileAddr srcAt endOf
  rw [Nat.add_mul,Nat.one_mul]
  rw [show p+i*(L*(J*q))+j*q+L*(J*q)=p+(i+1)*L*(J*q)+j*q by ring]
  omega

private theorem output_tile_eq (d q Z L i j : ℕ) :
    tileAddr d q (L*(Z*q)) i j = tileAddr d (L*(Z*q)) q j i := by
  unfold tileAddr srcAt; omega

theorem site_room (R : Room b q p d w L Z Y) (hi : i<Z) (hj : j<Y) :
    Transfer.Room b (tileAddr p (L*(Y*q)) q i j) (tileAddr d q (L*(Z*q)) i j) w (Y*q) (Z*q) L := by
  have p_End := site_end (p:=p) (L:=L) (q:=q) hi hj
  have d_End : tileAddr d q (L*(Z*q)) i j + L*(Z*q) ≤ endOf d q L Y Z := by
    rw [output_tile_eq]; exact site_end hj hi
  have pl : p ≤ tileAddr p (L*(Y*q)) q i j := by unfold tileAddr srcAt; omega
  have dl : d ≤ tileAddr d q (L*(Z*q)) i j := by unfold tileAddr srcAt; omega
  refine ⟨⟨Nat.mul_pos (by omega) R.qPos,p_End.trans R.fitSrc,R.size⟩,
    ⟨Nat.mul_pos (by omega) R.qPos,d_End.trans R.fitDst,R.size⟩,
    ⟨by decide,by simpa using R.fitWork,R.size⟩,?_,?_⟩
  · have a := R.srcWork; omega
  · have a := R.dstWork; omega

private theorem src_word_upper (R : Room b q p d w L Z Y) {i j r : ℕ}
    (hi : i<Z) (hj : j<Y) (hr : r<L) :
    p ≤ (addr b (tileAddr p (L*(Y*q)) q i j) (Y*q) r).val ∧
    (addr b (tileAddr p (L*(Y*q)) q i j) (Y*q) r).val < endOf p q L Z Y := by
  have R' := (site_room R hi hj).src
  unfold addr
  rw [word_exact (R'.valid hr)]
  refine ⟨by unfold tileAddr srcAt; omega,?_⟩
  have m := Nat.mul_lt_mul_of_pos_right hr R'.stridePos
  have h := site_end (p:=p) (L:=L) (q:=q) hi hj
  omega

private theorem dst_word_upper (R : Room b q p d w L Z Y) {i j r : ℕ}
    (hi : i<Z) (hj : j<Y) (hr : r<L) :
    d ≤ (addr b (tileAddr d q (L*(Z*q)) i j) (Z*q) r).val ∧
    (addr b (tileAddr d q (L*(Z*q)) i j) (Z*q) r).val < endOf d q L Y Z := by
  have R' := (site_room R hi hj).dst
  unfold addr
  rw [word_exact (R'.valid hr)]
  refine ⟨by unfold tileAddr srcAt; omega,?_⟩
  have m := Nat.mul_lt_mul_of_pos_right hr R'.stridePos
  have h := site_end (p:=d) (L:=L) (q:=q) hj hi
  rw [output_tile_eq]
  omega

private theorem io_disjoint (R : Room b q p d w L Z Y) {i i' j j' r a : ℕ}
    (hi : i<Z) (hi' : i'<Z) (hj : j<Y) (hj' : j'<Y) (hr : r<L) (ha : a<L) :
    addr b (tileAddr p (L*(Y*q)) q i j) (Y*q) r ≠
      addr b (tileAddr d q (L*(Z*q)) i' j') (Z*q) a := by
  have h₀ := src_word_upper R hi hj hr
  have h₁ := dst_word_upper R hi' hj' ha
  have s := R.banks
  intro e
  rw [e] at h₀
  omega

theorem dst_slot :
    addr b (tileAddr d q (L*(Z*q)) i j) (Z*q) r = slot b d q Z (j*L+r) i := by
  unfold addr tileAddr srcAt slot; congr 1;ring

theorem src_slot :
    addr b (tileAddr p (L*(Y*q)) q i j) (Y*q) r = slot b p q Y (i*L+r) j := by
  unfold addr tileAddr srcAt slot; congr 1;ring

private theorem dst_inj (R : Room b q p d w L Z Y)
    {i i' j j' r a : ℕ} (hi : i<Z) (hi' : i'<Z) (hj : j<Y) (hj' : j'<Y)
    (hr : r<L) (ha : a<L)
    (eq : addr b (tileAddr d q (L*(Z*q)) i j) (Z*q) r =
      addr b (tileAddr d q (L*(Z*q)) i' j') (Z*q) a) : i=i' ∧ j=j' := by
  have A := (site_room R hi hj).dst.valid hr
  have B := (site_room R hi' hj').dst.valid ha
  have e := congrArg Fin.val eq
  unfold addr at e
  rw [word_exact A,word_exact B] at e
  have eqn (i j r : ℕ) : tileAddr d q (L*(Z*q)) i j+r*(Z*q) =
      d+((j*L+r)*Z+i)*q := by unfold tileAddr srcAt;ring
  rw [eqn,eqn] at e
  have eq' : (j*L+r)*Z+i=(j'*L+a)*Z+i' := Nat.eq_of_mul_eq_mul_right R.qPos (by omega)
  have col := congrArg (fun x => x%Z) eq'
  have fm (x y : ℕ) (h : y<Z) : (x*Z+y)%Z=y := by
    rw [Nat.mul_comm x Z,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  rw [fm _ _ hi,fm _ _ hi'] at col
  refine ⟨col,?_⟩
  have rEq : j*L+r = j'*L+a := Nat.eq_of_mul_eq_mul_right (by omega : 0<Z) (by omega)
  rcases lt_trichotomy j j' with h|h|h
  · have k := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at k
    omega
  · exact h
  · have k := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at k
    omega

theorem geometry (R : Room b q p d w L Z Y) :
    Grid.Room b p d w (Y*q) (Z*q) (L*(Y*q)) q q (L*(Z*q)) L Z Y := by
  refine ⟨R.countZ,?_,?_,?_⟩
  · intro i hi
    refine ⟨R.countY,fun j hj => site_room R hi hj,?_,?_⟩
    · intro j hj j' hj' ne r hr a ha eq
      exact ne (dst_inj R hi hi hj hj' hr ha eq).2
    · intro j hj j' hj' r hr a ha
      exact io_disjoint R hi hi hj hj' hr ha
  · intro i hi i' hi' j hj j' hj' r hr a ha
    exact io_disjoint R hi hi' hj hj' hr ha
  · intro i hi i' hi' ne j hj j' hj' r hr a ha eq
    exact ne (dst_inj R hi hi' hj hj' hr ha eq).1

structure Args (s : State b) (p d w q H Z Y : ℕ) : Prop where
  src : s.reg 10=word b p
  dst : s.reg 11=word b d
  work : s.reg 12=word b w
  planes : s.reg 13=word b q
  zparts : s.reg 14=word b Z
  yparts : s.reg 15=word b Y
  lanes : s.reg 16=word b (2^H)
  depth : s.reg 17=word b H

def setup : List Op :=
  [.mov 19 10,.mov 20 11,.mov 21 14,.mov 23 13,.mov 24 15,.mov 34 12,
    .alu .mul 35 15 13,.alu .mul 36 14 13,.mov 37 16,.mov 38 17,
    .alu .mul 22 16 35,.mov 60 13,.alu .mul 61 16 36,.lit 62 1]

def code : Cmd := .seq (block setup) Grid.command

theorem setup_args (A : Args s p d w q H Z Y) :
    Grid.Args (execute setup s) p d w (Y*q) (Z*q) (2^H*(Y*q)) q q (2^H*(Z*q)) H Z Y := by
  let u := execute setup s
  have S : u.reg 35 = word b (Y*q) := by change Bin.eval .mul (s.reg 15) (s.reg 13)=_;rw [A.yparts,A.planes,wMul]
  have D : u.reg 36 = word b (Z*q) := by change Bin.eval .mul (s.reg 14) (s.reg 13)=_;rw [A.zparts,A.planes,wMul]
  refine ⟨A.src,A.dst,A.zparts,?_,A.planes,A.yparts,A.work,S,D,A.lanes,A.depth,A.planes,?_,rfl⟩
  · change Bin.eval .mul (s.reg 16) (u.reg 35) = _
    rw [A.lanes,S,wMul]
  · change Bin.eval .mul (s.reg 16) (u.reg 36) = _
    rw [A.lanes,D,wMul]

/-- The caller supplies block counts and one plane's physical offset.
The output is correct across the padded rectangle; arbitrary inactive
input lanes do not influence any active output bit. -/
theorem exec (A : Args s p d w q H Z Y) (R : Room b q p d w (2^H) Z Y) :
    ∃ t ticks, Exec code s ticks t ∧ ticks≤14+Grid.cost (2^H) H Z Y ∧
      (∀ r<Z*(2^H),∀ c<Y*(2^H),
        bit (t.mem (slot b d q Z c (r/(2^H)))) (r%(2^H)) =
        bit (s.mem (slot b p q Y r (c/(2^H)))) (c%(2^H))) ∧
      Grid.Frame s t d w (Z*q) q (2^H*(Z*q)) (2^H) Z Y := by
  let u := execute setup s
  obtain ⟨t,k,run,cost,frame,V⟩ := Grid.exec (setup_args A) (geometry R)
  refine ⟨t,14+k,.seq (block_exec _ _) run,by omega,?_,frame⟩
  intro r hr c hc
  have hL := Nat.two_pow_pos H
  have hR : r/(2^H)<Z := (Nat.div_lt_iff_lt_mul hL).mpr hr
  have hC : c/(2^H)<Y := (Nat.div_lt_iff_lt_mul hL).mpr hc
  have h := V _ hR _ hC _ (Nat.mod_lt c hL) _ (Nat.mod_lt r hL)
  unfold read at h
  rw [dst_slot,src_slot,Nat.div_add_mod' c (2^H),Nat.div_add_mod' r (2^H)] at h
  exact h

end WMI.StepTranspose.Rect
