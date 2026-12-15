import WMI.CostProfileFrame

/-! Specify the Schur update from the inverse actually present in the
small native kernel. It is sufficient to verify the left-inverse
identity. All statements include an empty selected tape. -/
namespace WMI.Cost.ProfileDriver.Schur
open WMI.TensorPrune.Order WMI.TensorPrune.Residual
open scoped Matrix
variable {F : Type} [Field F] {a m z n : ℕ}

def factor (V : Matrix (Fin z) (Fin n) F) (P : Fin a → Fin n)
    (I : Matrix (Fin a) (Fin a) F) : Matrix (Fin z) (Fin a) F :=
  V.submatrix id P * I

def rowBlock (U : Matrix (Fin m) (Fin n) F) (R : Fin a → Fin m) :
    Matrix (Fin a) (Fin n) F := U.submatrix R id

def realized (V : Matrix (Fin z) (Fin n) F) (R : Fin a → Fin m)
    (P : Fin a → Fin n) (I : Matrix (Fin a) (Fin a) F) :
    (Fin m → F) →ₗ[F] (Fin z → F) :=
  ((factor V P I).mulVecLin).comp (projection R)

def update (U : Matrix (Fin m) (Fin n) F) (V : Matrix (Fin z) (Fin n) F)
    (R : Fin a → Fin m) (P : Fin a → Fin n) (I : Matrix (Fin a) (Fin a) F) :
    Matrix (Fin z) (Fin n) F :=
  V - factor V P I * rowBlock U R

/-- This is the identity checked on the small inverse from RAM. -/
def LeftInverse (U : Matrix (Fin m) (Fin n) F) (R : Fin a → Fin m)
    (P : Fin a → Fin n) (I : Matrix (Fin a) (Fin a) F) : Prop :=
  I*minorBlock U R P = 1

theorem agrees_column (U : Matrix (Fin m) (Fin n) F) (V : Matrix (Fin z) (Fin n) F)
    (R : Fin a → Fin m) (P : Fin a → Fin n) (I : Matrix (Fin a) (Fin a) F)
    (hK : LeftInverse U R P I) (j : Fin a) :
    realized V R P I (col U (P j)) = col V (P j) := by
  let K := minorBlock U R P
  let B := V.submatrix id P
  change (B*I) *ᵥ (fun i => U (R i) (P j)) = _
  have hcol : (fun i => U (R i) (P j))=K *ᵥ Pi.single j 1 := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hcol,Matrix.mulVec_mulVec,Matrix.mul_assoc,hK,Matrix.mul_one,Matrix.mulVec_single_one]
  rfl

theorem agrees (U : Matrix (Fin m) (Fin n) F) (V : Matrix (Fin z) (Fin n) F)
    (R : Fin a → Fin m) (P : Fin a → Fin n) (I : Matrix (Fin a) (Fin a) F)
    (hK : LeftInverse U R P I) {S : Finset (Fin n)} (cover : ∀ j ∈ S, j ∈ Set.range P) :
    ∀ j ∈ S, col V j = realized V R P I (col U j) := by
  intro j hj
  obtain ⟨k,rfl⟩ := cover j hj
  exact (agrees_column U V R P I hK k).symm

theorem actual_update (U : Matrix (Fin m) (Fin n) F) (V : Matrix (Fin z) (Fin n) F)
    (R : Fin a → Fin m) (P : Fin a → Fin n) (I : Matrix (Fin a) (Fin a) F) :
    update U V R P I =
      Matrix.of (fun i j => lower (col U) (col V) (realized V R P I) j i) := by
  ext i j
  rfl

theorem selected_zero (U : Matrix (Fin m) (Fin n) F) (V : Matrix (Fin z) (Fin n) F)
    (R : Fin a → Fin m) (P : Fin a → Fin n) (I : Matrix (Fin a) (Fin a) F)
    (hK : LeftInverse U R P I) (j : Fin a) :
    col (update U V R P I) (P j) = 0 := by
  funext i
  rw [actual_update]
  change V i (P j)-(realized V R P I (col U (P j))) i=0
  rw [agrees_column U V R P I hK]
  exact sub_self _

theorem nonsingular_inverse (U : Matrix (Fin m) (Fin n) F)
    (R : Fin a → Fin m) (P : Fin a → Fin n) (I : Matrix (Fin a) (Fin a) F)
    (hK : LeftInverse U R P I) (det : (minorBlock U R P).det ≠ 0) :
    I=(minorBlock U R P)⁻¹ := by
  let K := minorBlock U R P
  have hu : IsUnit K.det := isUnit_iff_ne_zero.mpr det
  calc
    I = I*(K*K⁻¹) := by rw [Matrix.mul_nonsing_inv K hu,Matrix.mul_one]
    _ = K⁻¹ := by rw [←Matrix.mul_assoc,show I*K=1 from hK,Matrix.one_mul]

/-- The empty-pivot fast path can reuse V and need not read an inverse
or evaluate any scalar product. -/
theorem empty_update (U : Matrix (Fin m) (Fin n) F) (V : Matrix (Fin z) (Fin n) F)
    (R : Fin 0 → Fin m) (P : Fin 0 → Fin n) (I : Matrix (Fin 0) (Fin 0) F) :
    update U V R P I=V := by
  ext i j
  simp [update]

theorem empty_transform (V : Matrix (Fin z) (Fin n) F)
    (R : Fin 0 → Fin m) (P : Fin 0 → Fin n) (I : Matrix (Fin 0) (Fin 0) F) :
    realized V R P I=0 := by
  ext f i
  simp [realized,Matrix.mulVec, dotProduct]

end WMI.Cost.ProfileDriver.Schur

