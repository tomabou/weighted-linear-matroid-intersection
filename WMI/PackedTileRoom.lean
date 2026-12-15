import WMI.PackedTileSpill

/-! Real ranges for both tile copies and the partial result. One padded
result row bounds even a strided interior tile beginning at column j>0.
The register archive starts after that padded row. -/
namespace WMI.Packed.Tile
open WMI.PivotCache
variable {b q p k w U V C tmp tile lease i j h a d c : ℕ}

structure WholeRoom (b q p k w U V C tmp tile lease : ℕ) : Prop where
  qPos : 0<q
  qFit : q<2^b
  pFit : p<2^b
  kFit : k<2^b
  wFit : w<2^b
  left : U+p*k*q≤C
  right : V+k*w*q≤C
  guard : C+(p+1)*w*q≤tmp
  padding : tmp+q≤tile
  tiles : (p*k+k*w)*q≤lease
  space : tile+lease<2^b

structure Slice (p k w i j h a d c : ℕ) : Prop where
  rows : i+a≤p
  inner : h+d≤k
  cols : j+c≤w

def lhs (U i h k q : ℕ) := U+i*(k*q)+h*q
def rhs (V h j w q : ℕ) := V+h*(w*q)+j*q
def dest (C i j w q : ℕ) := C+i*(w*q)+j*q

structure TileRoom (b q k w U V C tmp tile lease i j h a d c : ℕ) : Prop where
  left : Gather.Room b (lhs U i h k q) tile (k*q) (d*q) a (d*q)
  right : Gather.Room b (rhs V h j w q) (tile+a*d*q) (w*q) (c*q) d (c*q)
  apart : Gather.Separated tile (d*q) a (d*q) (rhs V h j w q)
    (tile+a*d*q) (w*q) (c*q) d (c*q)
  tileFit : (a*d+d*c)*q≤lease
  accum : dest C i j w q+a*(w*q)≤tmp

theorem room_for_slice (R : WholeRoom b q p k w U V C tmp tile lease)
    (S : Slice p k w i j h a d c)
    (kd : d*q<2^b) (wc : c*q<2^b) :
    TileRoom b q k w U V C tmp tile lease i j h a d c := by
  have lhs_low (x : ℕ) (hx : x<a) : lhs U i h k q+x*(k*q)+d*q≤C := by
    have l : (i+x+1)*k*q≤p*k*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := S.rows;omega))
    have d : (h+d)*q≤k*q := Nat.mul_le_mul_right _ S.inner
    unfold lhs
    nlinarith [R.left]
  have rhs_low (x : ℕ) (hx : x<d) : rhs V h j w q+x*(w*q)+c*q≤C := by
    have l : (h+x+1)*w*q≤k*w*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := S.inner;omega))
    have d : (j+c)*q≤w*q := Nat.mul_le_mul_right _ S.cols
    unfold rhs
    nlinarith [R.right]
  have leftPack (x : ℕ) (hx : x<a) : tile+x*(d*q)+d*q≤tile+a*d*q := by
    have H := Nat.mul_le_mul_right (d*q) (Nat.succ_le_of_lt hx)
    rw [Nat.succ_mul] at H
    nlinarith
  have rightPack (x : ℕ) (hx : x<d) : tile+a*d*q+x*(c*q)+c*q≤tile+(a*d+d*c)*q := by
    have H := Nat.mul_le_mul_right (c*q) (Nat.succ_le_of_lt hx)
    rw [Nat.succ_mul] at H
    nlinarith
  have tileFit : (a*d+d*c)*q≤lease :=
    (Nat.mul_le_mul_right q (Nat.add_le_add (Nat.mul_le_mul (by have := S.rows;omega : a≤p)
      (by have := S.inner;omega : d≤k)) (Nat.mul_le_mul (by have := S.inner;omega : d≤k)
      (by have := S.cols;omega : c≤w)))).trans R.tiles
  have Ch : C≤tile := (Nat.le_add_right _ _).trans (R.guard.trans (R.padding.trans' (Nat.le_add_right _ _)))
  have la : Gather.Room b (lhs U i h k q) tile (k*q) (d*q) a (d*q) :=
    ⟨fun x hx => (lhs_low x hx).trans (Ch.trans (by have := R.space;omega)),
      fun x hx => (leftPack x hx).trans (by have := R.space; nlinarith),
      (by have := S.rows; have := R.pFit;omega),kd,Nat.mul_le_mul_right q (by have := S.inner;omega),
      le_rfl,fun x hx y _ => Or.inl ((lhs_low x hx).trans (Ch.trans (Nat.le_add_right _ _)))⟩
  have rb : Gather.Room b (rhs V h j w q) (tile+a*d*q) (w*q) (c*q) d (c*q) :=
    ⟨fun x hx => (rhs_low x hx).trans (Ch.trans (by have := R.space;omega)),
      fun x hx => (rightPack x hx).trans (by have := R.space;omega),
      (by have := S.inner; have := R.kFit;omega),wc,Nat.mul_le_mul_right q (by have := S.cols;omega),
      le_rfl,fun x hx y hy => Or.inl ((rhs_low x hx).trans (Ch.trans (by omega)))⟩
  refine ⟨la,rb,?_,tileFit,?_⟩
  · intro x hx y hy
    exact ⟨Or.inr ((rhs_low y hy).trans (Ch.trans (Nat.le_add_right _ _))),
      Or.inl ((leftPack x hx).trans (Nat.le_add_right _ _))⟩
  · unfold dest
    have left := Nat.mul_le_mul_right (w*q) S.rows
    have col := Nat.mul_le_mul_right q (by have := S.cols;omega : j≤w)
    have bound := R.guard
    nlinarith

end WMI.Packed.Tile
