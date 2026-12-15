import WMI.PivotCrossPermute

/-! # Algebraic interface for the opposite orientation
Transposing the view swaps the two rank-one factors; no unproved
identity about weighted support or feasibility enters this theorem.
-/
namespace WMI.PivotCache.CrossBlock
variable {F : Type} [Field F] {r n : ℕ} (C : Cache F r n)

def transposed : Cache F n r :=
  ⟨C.base.transpose, C.history.map fun o => ⟨o.v,o.u⟩⟩

omit [Field F] in
@[simp] theorem transposed_length : (transposed C).history.length=C.history.length := by
  simp [transposed]

@[simp] theorem transposed_eval (i : Fin n) (j : Fin r) :
    (transposed C).eval i j=C.eval j i := by
  unfold Cache.eval transposed
  simp only [Matrix.of_apply,Matrix.transpose_apply,List.map_map,Function.comp_def,Outer.term]
  have h : (fun o : Outer F r n => o.v i * o.u j)=(fun o : Outer F r n => o.u j * o.v i) := by
    funext o; exact mul_comm _ _
  rw [h]

omit [Field F] in
theorem transposed_left (i : Fin n) (j : Fin (transposed C).history.length) :
    (transposed C).left i j = C.right (Fin.cast (transposed_length C) j) i := by
  simp [transposed,Cache.left,Cache.right,Fin.cast]
  rfl

omit [Field F] in
theorem transposed_right (i : Fin (transposed C).history.length) (j : Fin r) :
    (transposed C).right i j = C.left j (Fin.cast (transposed_length C) i) := by
  simp [transposed,Cache.left,Cache.right,Fin.cast]
  rfl

end WMI.PivotCache.CrossBlock

