import WMI.PivotReverseMirror
import WMI.TwinSlabBounds

/-! The priority mirror fits in slab 3. Slabs 1 and 2 are Vᵀ; the
per-cut immutable directory beginning at slab 4 is disjoint from all
writes of this mirror (both normal U appends and baseline refresh). -/
namespace WMI.PivotCache.ReverseMirror.Place
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {q r n H g h b : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}

def unit (q n : ℕ) := (n+2)^(q+5)
def start (P : Engines e η g h) (n : ℕ) := PlaceFixed.slabBase P n 3
def region (P : Engines e η g h) (n j : ℕ) := start P n+j*unit q n
def u (P : Engines e η g h) (n : ℕ) := region P n 1
def stage (P : Engines e η g h) (n : ℕ) := region P n 2
def baseline (P : Engines e η g h) (n : ℕ) := region P n 3
def tile (P : Engines e η g h) (n : ℕ) := region P n 4
def limit (P : Engines e η g h) (n : ℕ) := region P n 5
def map (P : Engines e η g h) (n : ℕ) := start P n
def inverse (P : Engines e η g h) (r n : ℕ) := start P n+r
def packets (P : Engines e η g h) (r n : ℕ) := start P n+2*r

theorem limit_slab (P : Engines e η g h) (hn : 0<n) :
    limit P n≤PlaceFixed.slabBase P n 4 := by
  have H : 5≤(n+2)^2 := by nlinarith
  have K := Nat.mul_le_mul_right (unit q n) H
  have E : (n+2)^2*unit q n=PlaceFixed.slabWidth q n := by
    unfold unit PlaceFixed.slabWidth
    rw [← Nat.pow_add]
    congr 1
    omega
  unfold limit region start PlaceFixed.slabBase
  rw [E] at K
  omega

theorem limit_cell (P : Engines e η g h) (R : Twin.Space q r n g h) :
    limit P n+2≤P.cell n := by
  have L := limit_slab P (R.pos.trans_le R.rank)
  have H := PlaceFixed.slab_limit P R
  unfold PlaceFixed.slabBase at L H
  omega

private theorem padded (x L : ℕ) : Rows.parts x L*L≤x+L :=
  (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

private theorem roomNumeric (q n : ℕ) (hn : 0<n) :
    10*q*((n+2)*(n+2))≤unit q n := by
  let A := n+2
  have h₁ : 1≤A := by unfold A;omega
  have hk : q≤A^q := (Nat.lt_two_pow_self (n:=q)).le.trans (Nat.pow_le_pow_left (by unfold A;omega) q)
  have h : 10≤A^3 := (by decide : 10≤3^3).trans (Nat.pow_le_pow_left (by unfold A;omega) 3)
  calc
    _ ≤ A^3*A^q*(A*A) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h hk)
    _ = _ := by
      unfold unit
      change A^3*A^q*(A*A)=A^(q+5)
      rw [←pow_two,←Nat.pow_add,←Nat.pow_add]
      congr 1
      omega

private theorem roomMap (q n : ℕ) (hn : 0<n) : 5*(n+2)≤unit q n := by
  let A := n+2
  have h₁ : 3≤A := by unfold A;omega
  have h₂ : 5≤A^2 := by nlinarith
  have p : 5*A≤A^3 := by rw [show (3:ℕ)=2+1 by rfl,Nat.pow_succ];exact Nat.mul_le_mul_right _ h₂
  exact p.trans (Nat.pow_le_pow_right (by omega : 0<A) (by omega))

theorem sizes (R : Twin.Space q r n g h) (hL : 2^H≤n+2) (hq : 0<q) :
    (r+1)*Start.leftStride q r≤unit q n ∧
    Planes.endSrc 0 q H r (cols r n)≤unit q n ∧
    Planes.endDst 0 q H r (cols r n)≤unit q n ∧
    2^H≤unit q n ∧ 2*r+Rows.parts (cols r n) (2^H)≤unit q n := by
  let A := n+2
  let L := (2:ℕ)^H
  have hA : 1≤A := by unfold A;omega
  have sq : 1≤A*A := Nat.mul_pos hA hA
  have hN : 0<n := R.pos.trans_le R.rank
  have rl := roomNumeric q n hN
  have rb := roomMap q n hN
  have K : cols r n≤3*A := by have := R.rank;unfold A cols;omega
  have rk : r+1≤A := by have := R.rank;unfold A;omega
  have xs : Rows.parts r L*L+1≤3*A := by
    have := padded r L
    change L≤A at hL
    omega
  have ys : Rows.parts (cols r n) L*L+1≤5*A := by
    have := padded (cols r n) L
    change L≤A at hL
    omega
  have xr : Rows.parts r L≤A := (Rows.parts_le (n:=r) (Nat.two_pow_pos H)).trans (show r≤A by omega)
  have yr : Rows.parts (cols r n) L≤3*A := (Rows.parts_le (n:=cols r n) (Nat.two_pow_pos H)).trans K
  have ux : (r+1)*Start.leftStride q r≤A*A*q := by
    unfold Start.leftStride
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right q (Nat.mul_le_mul rk rk)
  have Ax := Nat.mul_le_mul xs (Nat.mul_le_mul_right q yr)
  have Ay := Nat.mul_le_mul ys (Nat.mul_le_mul_right q xr)
  rw [show 3*A*(3*A*q)=9*(A*A*q) by ring] at Ax
  rw [show 5*A*(A*q)=5*(A*A*q) by ring] at Ay
  have qA : q≤A*A*q := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right q sq
  change 10*q*(A*A)≤unit q n at rl
  rw [show 10*q*(A*A)=10*(A*A*q) by ring] at rl
  refine ⟨ux.trans (by omega),?_,?_,?_,?_⟩
  · change 0+(Rows.parts r L*L+1)*(Rows.parts (cols r n) L*q)+q≤unit q n
    omega
  · change 0+(Rows.parts (cols r n) L*L+1)*(Rows.parts r L*q)+q≤unit q n
    omega
  · exact hL.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<5)).trans rb)
  · change 5*A≤unit q n at rb
    have rr : r≤A := rk.trans' (Nat.le_succ _)
    change 2*r+Rows.parts (cols r n) L≤unit q n
    omega

theorem can_transpose (R : Room P (PlaceFixed.layout P r n H perm) H b)
    (hL : 2^H≤n+2) (fit : P.cell n≤2^b) :
    Planes.Room b q (stage P n) (baseline P n) (tile P n) H r (cols r n) := by
  have h := R.planes false
  have Z := sizes (H:=H) R.old hL h.qPos
  have S : Planes.endSrc (stage P n) q H r (cols r n)≤baseline P n := by
    have g := Z.2.1
    change 0+(Rows.parts r (2^H)*2^H+1)*(Rows.parts (cols r n) (2^H)*q)+q≤unit q n at g
    unfold Planes.endSrc Rect.endOf stage baseline region Planes.Z
    rw [show start P n+2*unit q n+(Rows.parts r (2^H)*2^H+1)*(Rows.parts (cols r n) (2^H)*q)+q=
      start P n+2*unit q n+((Rows.parts r (2^H)*2^H+1)*(Rows.parts (cols r n) (2^H)*q)+q) by ring]
    omega
  have D : Planes.endDst (baseline P n) q H r (cols r n)≤tile P n := by
    have g := Z.2.2.1
    change 0+(Rows.parts (cols r n) (2^H)*2^H+1)*(Rows.parts r (2^H)*q)+q≤unit q n at g
    unfold Planes.endDst Rect.endOf baseline tile region Planes.Z
    omega
  have T : tile P n+2^H≤limit P n := by
    have := Z.2.2.2.1
    unfold tile limit region
    omega
  have E := (Nat.le_add_right _ _).trans ((limit_cell P R.old).trans fit)
  have tileFit := T.trans E
  have Dfit := D.trans (Nat.le_add_right _ _ |>.trans tileFit)
  have bd : baseline P n≤Planes.endDst (baseline P n) q H r (cols r n) := by
    unfold Planes.endDst Rect.endOf
    omega
  have Sfit := S.trans (bd.trans Dfit)
  have le : baseline P n≤tile P n := by unfold baseline tile region;omega
  exact ⟨h.qPos,R.hB,Sfit,Dfit,tileFit,h.xyz,h.xyy,Or.inl S,Or.inl (S.trans le),Or.inl D⟩

end WMI.PivotCache.ReverseMirror.Place
