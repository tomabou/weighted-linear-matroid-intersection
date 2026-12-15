import WMI.TensorGaussImage
import WMI.TensorGaussSwapImage

/-! Convert the same augmented data between the swap, strided-pivot search,
normalization and row-sweep views. -/
namespace WMI.TensorPrune.GaussPivot
open WMI.RAM WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Gauss (Square)
open WMI.TensorPrune.GaussImage
variable {F : Type} [Field F] {b q n : ℕ} {s : State b}

omit [Field F] in
theorem to_swap {e : F ≃ Fin q} {base : ℕ} {A B : Square F n}
    (H : Holds e s base A B) : GaussSwap.Image e s base A B := by
  intro i j
  have hl := H i (colAug j)
  have hr := H i ((j.natAdd n).cast (by omega))
  refine ⟨?_,?_⟩
  · rw [colAug,block_left] at hl
    exact hl
  · rw [block_right] at hr
    simpa only [GaussSwap.atRow,Fin.val_cast,Fin.val_natAdd,Nat.add_assoc] using hr

omit [Field F] in
theorem of_swap {e : F ≃ Fin q} {base : ℕ} {A B : Square F n}
    (H : GaussSwap.Image e s base A B) : Holds e s base A B := by
  intro i j
  let j' : Fin (n+n) := j.cast (by omega)
  have he : (j'.cast (by omega) : Fin (2*n))=j := rfl
  rw [←he]
  refine Fin.addCases ?_ ?_ j'
  · intro k
    rw [block_left]
    exact (H i k).1
  · intro k
    rw [block_right]
    simpa only [GaussSwap.atRow,Fin.val_cast,Fin.val_natAdd,Nat.add_assoc] using (H i k).2

def suffixAt (p : Fin n) (i : Fin (n-p.val)) : Fin n :=
  ⟨p.val+i.val,by have := p.isLt;have := i.isLt;omega⟩

def column (A : Square F n) (p : Fin n) : List F :=
  List.ofFn (fun j => A (suffixAt p j) p)

omit [Field F] in
theorem column_ofFn {e : F ≃ Fin q} {r addr pitch : ℕ} (V : Fin r → F)
    (H : ∀ i : Fin r, s.mem (word b (addr+i.val*pitch))=enc e b (V i)) :
    GaussScan.Column e s addr pitch (List.ofFn V) := by
  induction r generalizing addr with
  | zero => simp [GaussScan.Column]
  | succ r ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using H 0,ih (fun j => V j.succ) ?_⟩
    intro j
    have hj := H j.succ
    simpa only [Fin.val_succ,Nat.add_mul,Nat.one_mul,←Nat.add_assoc,Nat.add_right_comm] using hj

omit [Field F] in
theorem physical_column {e : F ≃ Fin q} {base : ℕ} {A B : Square F n}
    (H : Holds e s base A B) (p : Fin n) :
    GaussScan.Column e s (base+p.val*(2*n)+p.val) (2*n) (column A p) := by
  apply column_ofFn
  intro j
  have h := H (suffixAt p j) (colAug p)
  rw [colAug,block_left] at h
  change s.mem (word b (base+(p.val+j.val)*(2*n)+p.val))=enc e b (A (suffixAt p j) p) at h
  rw [Nat.add_mul,←Nat.add_assoc,Nat.add_right_comm _ (j.val*(2*n)) p.val] at h
  exact h

theorem nonzero_column {K A B : Square F n} {p : Fin n} (G : Gauss.Good K A B p.val) :
    ∃ x ∈ column A p, x≠0 := by
  obtain ⟨i,hp,hn⟩ := Gauss.pivot_exists A p G.det G.cols
  let j : Fin (n-p.val) := ⟨i.val-p.val,by have := i.isLt;omega⟩
  have he : suffixAt p j=i := Fin.ext (by dsimp [suffixAt,j];omega)
  refine ⟨A i p,?_,hn⟩
  apply List.mem_ofFn.mpr
  exact ⟨j,by rw [he]⟩

end WMI.TensorPrune.GaussPivot
