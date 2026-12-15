import WMI.TensorAugment
import WMI.TensorGaussRows
import WMI.TensorGaussScan

/-! Pointwise physical augmented image with the same layout as the native
minor/identity constructor, and connections to row and strided-column loops. -/
namespace WMI.TensorPrune.GaussImage
open WMI.RAM WMI.PivotCache.Word
open WMI.TensorPrune.Gauss (Square)
variable {F : Type} [Field F] {b q n : ℕ} {s : State b}

def blockVal (A B : Square F n) (i : Fin n) (j : Fin (2*n)) : F :=
  Fin.addCases (A i) (B i) (Fin.cast (by omega) j)

def Holds (e : F ≃ Fin q) (s : State b) (base : ℕ) (A B : Square F n) : Prop :=
  ∀ i j, s.mem (word b (base+i.val*(2*n)+j.val))=enc e b (blockVal A B i j)

omit [Field F] in
@[simp] theorem block_left (A B : Square F n) (i j : Fin n) :
    blockVal A B i ((j.castAdd n).cast (by omega)) = A i j := by
  unfold blockVal
  have eq : (Fin.cast (show 2*n=n+n by omega) (Fin.cast (show n+n=2*n by omega) (j.castAdd n)) : Fin (n+n)) = j.castAdd n :=
    Fin.ext rfl
  rw [eq,Fin.addCases_left]

omit [Field F] in
@[simp] theorem block_right (A B : Square F n) (i j : Fin n) :
    blockVal A B i ((j.natAdd n).cast (by omega)) = B i j := by
  unfold blockVal
  have eq : (Fin.cast (show 2*n=n+n by omega) (Fin.cast (show n+n=2*n by omega) (j.natAdd n)) : Fin (n+n)) = j.natAdd n :=
    Fin.ext rfl
  rw [eq,Fin.addCases_right]

omit [Field F] in
theorem cells_of {e : F ≃ Fin q} {d p : ℕ} (X : Fin d → F)
    (H : ∀ j : Fin d, s.mem (word b (p+j.val))=enc e b (X j)) :
    Cells e s p (List.ofFn X) := by
  induction d generalizing p with
  | zero => simp [Cells]
  | succ d ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using H 0,ih (fun j => X j.succ) ?_⟩
    intro j
    simpa [Nat.add_assoc,Nat.add_comm 1] using H j.succ

omit [Field F] in
theorem Holds.row {e : F ≃ Fin q} {base : ℕ} {A B : Square F n}
    (H : Holds e s base A B) (i : Fin n) :
    Cells e s (base+i.val*(2*n)) (List.ofFn (blockVal A B i)) :=
  cells_of _ (H i)

theorem of_augment {e : F ≃ Fin q} {dst m : ℕ} {M : Matrix (Fin m) (Fin n) F}
    {sel : Fin n → Fin m} (H : Augment.Image e s dst M sel) :
    Holds e s dst (Augment.Selected M sel) 1 := by
  classical
  intro i j
  let j' : Fin (n+n) := j.cast (by omega)
  have he : (j'.cast (by omega) : Fin (2*n))=j := rfl
  rw [←he]
  refine Fin.addCases ?_ ?_ j'
  · intro a
    change s.mem (word b (dst+i.val*(2*n)+a.val)) = _
    simpa [Augment.Selected] using (H i a).1
  · intro a
    change s.mem (word b (dst+i.val*(2*n)+(n+a.val))) = _
    rw [block_right,Matrix.one_apply]
    simpa [Nat.add_assoc] using (H i a).2

omit [Field F] in
theorem rows_of {e : F ≃ Fin q} {p d r : ℕ} (X : Fin r → Fin d → F)
    (H : ∀ i : Fin r, Cells e s (p+i.val*d) (List.ofFn (X i))) :
    GaussRows.Image e s p (List.ofFn X) := by
  induction r generalizing p with
  | zero => simp [GaussRows.Image]
  | succ r ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using H 0,ih (fun i => X i.succ) (p:=p+d) ?_⟩
    intro i
    have hi := H i.succ
    simpa only [Fin.val_succ,Nat.add_mul,Nat.one_mul,←Nat.add_assoc,Nat.add_right_comm] using hi

omit [Field F] in
theorem rows_get {e : F ≃ Fin q} {p d r : ℕ} (X : Fin r → Fin d → F)
    (H : GaussRows.Image e s p (List.ofFn X)) (i : Fin r) :
    Cells e s (p+i.val*d) (List.ofFn (X i)) := by
  induction r generalizing p with
  | zero => exact i.elim0
  | succ r ih =>
    rw [List.ofFn_succ] at H
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using H.1
    · have hj := ih (fun j => X j.succ) H.2 j
      simpa only [Fin.val_succ,Nat.add_mul,Nat.one_mul,←Nat.add_assoc,Nat.add_right_comm] using hj

omit [Field F] in
theorem of_rows {e : F ≃ Fin q} {base : ℕ} {A B : Square F n}
    (H : GaussRows.Image e s base (List.ofFn (blockVal A B))) :
    Holds e s base A B := by
  intro i j
  have h := rows_get _ H i
  let j' : Fin (List.ofFn (blockVal A B i)).length := ⟨j.val,by simp⟩
  simpa [j'] using GaussReduce.cell h j'

theorem model_rows {m d : ℕ} (p : Fin d) (V : Fin d → F)
    (X : Fin m → Fin d → F) (i : ℕ) :
    GaussRows.Model p V i (List.ofFn X) =
      List.ofFn (fun j => GaussSweep.transformed (i+j.val) p.val p (X j) V) := by
  induction m generalizing i with
  | zero => simp [GaussRows.Model]
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [GaussRows.Model,Fin.val_zero,Nat.add_zero,List.cons.injEq,true_and]
    rw [ih]
    congr 1
    funext j
    simp [Nat.add_assoc,Nat.add_comm 1]

def colAug (p : Fin n) : Fin (2*n) := (p.castAdd n).cast (by omega)
def normalized (A B : Square F n) (p : Fin n) : Fin (2*n) → F :=
  fun j => (A p p)⁻¹*blockVal A B p j

theorem transform_step (A B : Square F n) (p i : Fin n) :
    GaussSweep.transformed i.val p.val (colAug p) (blockVal A B i) (normalized A B p) =
      blockVal (Gauss.step A A p) (Gauss.step A B p) i := by
  funext j
  let j' : Fin (n+n) := j.cast (by omega)
  have he : (j'.cast (by omega) : Fin (2*n))=j := rfl
  rw [←he]
  refine Fin.addCases ?_ ?_ j'
  · intro k
    have eq : i.val=p.val ↔ i=p := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
    rw [block_left]
    by_cases h : i=p <;> simp [GaussSweep.transformed,Gauss.step,normalized,colAug,eq,h]
  · intro k
    have eq : i.val=p.val ↔ i=p := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
    rw [block_right]
    have hb (r : Fin n) :
        blockVal A B r ((k.addNat n).cast (show n+n=2*n by omega))=B r k := by
      rw [show ((k.addNat n).cast (show n+n=2*n by omega) : Fin (2*n)) =
        ((k.natAdd n).cast (show n+n=2*n by omega)) from Fin.ext (Nat.add_comm _ _),block_right]
    by_cases h : i=p <;> simp [GaussSweep.transformed,Gauss.step,normalized,colAug,eq,h,hb]

theorem of_sweep {e : F ≃ Fin q} {base : ℕ} {A B : Square F n} {p : Fin n}
    (H : GaussRows.Image e s base
      (GaussRows.Model (colAug p) (normalized A B p) 0 (List.ofFn (blockVal A B)))) :
    Holds e s base (Gauss.step A A p) (Gauss.step A B p) := by
  apply of_rows
  rw [model_rows] at H
  simpa only [Nat.zero_add,show (colAug p).val=p.val from rfl,transform_step] using H

end WMI.TensorPrune.GaussImage
