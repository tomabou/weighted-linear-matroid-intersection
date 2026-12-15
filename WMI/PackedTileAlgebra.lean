import WMI.PackedTileSchedule

/-! Algebraic accumulator state for the physical tiled call.
Every update only extends the already-billed prefix of the inner
index interval. Zero-length histories give exact zero, not advice. -/
namespace WMI.Packed.Tile
open scoped BigOperators Matrix
variable {F : Type} [Field F] {p k w a d c i j h : ℕ}
variable (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F)

def productPrefix (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F)
    (hist : ℕ) (r : Fin p) (z : Fin w) : F :=
  ∑ j ∈ Finset.range hist, if hj : j<k then A r ⟨j,hj⟩*B ⟨j,hj⟩ z else 0

def subIndex {o n m : ℕ} (room : o+n≤m) (x : Fin n) : Fin m :=
  ⟨o+x.val,by have := x.isLt;omega⟩

def leftTile (A : Matrix (Fin p) (Fin k) F) (ri : i+a≤p) (hi : h+d≤k) :
    Matrix (Fin a) (Fin d) F := A.submatrix (subIndex ri) (subIndex hi)
def rightTile (B : Matrix (Fin k) (Fin w) F) (hi : h+d≤k) (cj : j+c≤w) :
    Matrix (Fin d) (Fin c) F := B.submatrix (subIndex hi) (subIndex cj)
def prefixTile (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F)
    (hist : ℕ) (ri : i+a≤p) (cj : j+c≤w) : Matrix (Fin a) (Fin c) F :=
  fun row col => productPrefix A B hist (subIndex ri row) (subIndex cj col)

theorem prefix_zero (i : Fin p) (j : Fin w) : productPrefix A B 0 i j=0 := by
  simp [productPrefix]

theorem prefix_full (i : Fin p) (j : Fin w) : productPrefix A B k i j=(A*B) i j := by
  rw [Matrix.mul_apply]
  exact (Finset.sum_fin_eq_sum_range (fun l : Fin k => A i l*B l j)).symm

theorem prefix_grow (ri : i+a≤p) (hi : h+d≤k) (cj : j+c≤w) :
    prefixTile A B h ri cj + leftTile A ri hi * rightTile B hi cj =
      prefixTile A B (h+d) ri cj := by
  ext x y
  rw [Matrix.add_apply,Matrix.mul_apply,Finset.sum_fin_eq_sum_range]
  unfold prefixTile productPrefix
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := Finset.mem_range.mp hv
  have fit : h+v<k := by omega
  rw [dite_eq_left hv',dite_eq_left fit]
  rfl

end WMI.Packed.Tile
