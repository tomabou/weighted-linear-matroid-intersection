import WMI.GXPivot
import WMI.PackedUniform

/-!
# The adaptive rank-one dictionary cache

The active dictionary is one immutable baseline and a chronological list of
outer products since the last flush. The new pair is computed from the
*current* pivot row and entering column. No subsequent candidate, pivot or
outcome is an input. Factors retain permanent column labels; the basis
slot map changes separately. Singleton coordinates are handled by the GX
dictionary's ordered basis, not a special field oracle.
-/
namespace WMI.PivotCache

open WMI.GX WMI.RAM
variable {F : Type} [Field F] {r n : Nat}

abbrev Mat (F : Type) (r n : Nat) := Matrix (Fin r) (Fin n) F

structure Outer (F : Type) (r n : Nat) where
  u : Fin r → F
  v : Fin n → F

def Outer.term (o : Outer F r n) (i : Fin r) (e : Fin n) := o.u i * o.v e

structure Cache (F : Type) (r n : Nat) where
  base : Mat F r n
  history : List (Outer F r n)

def Cache.eval (C : Cache F r n) : Mat F r n :=
  Matrix.of fun i j => C.base i j + (C.history.map (fun o => o.term i j)).sum

def Cache.left (C : Cache F r n) : Mat F r C.history.length :=
  Matrix.of fun i k => C.history[k].u i

def Cache.right (C : Cache F r n) : Mat F C.history.length n :=
  Matrix.of fun k j => C.history[k].v j

theorem Cache.product (C : Cache F r n) :
    C.eval = C.base + C.left * C.right := by
  ext i j
  simp only [Cache.eval, Cache.left, Cache.right, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Outer.term, add_right_inj]
  rw [← Fin.sum_univ_getElem]
  simp only [List.getElem_map]
  apply Fintype.sum_equiv (finCongr (List.length_map (as := C.history) (fun o => o.u i * o.v j)))
  intro k; rfl

def Cache.flush (C : Cache F r n) : Cache F r n := ⟨C.base + C.left * C.right, []⟩

@[simp] theorem Cache.flush_eval (C : Cache F r n) : C.flush.eval = C.eval := by
  rw [Cache.product C]
  ext i j
  simp [Cache.flush, Cache.eval]

@[simp] theorem Cache.flush_length (C : Cache F r n) : C.flush.history.length = 0 := rfl

def Cache.prepare (C : Cache F r n) (i : Fin r) (e : Fin n) : Outer F r n where
  u := fun j => ((if j = i then 1 else 0) - C.eval j e) / C.eval i e
  v := fun f => C.eval i f

def Cache.push (C : Cache F r n) (o : Outer F r n) : Cache F r n :=
  { C with history := C.history ++ [o] }

theorem Cache.push_eval (C : Cache F r n) (i : Fin r) (e : Fin n) :
    (C.push (C.prepare i e)).eval = pivot C.eval i e := by
  ext j f
  simp [Cache.push, Cache.prepare, Cache.eval, Outer.term, pivot, add_assoc]

def Cache.insert (cap : Nat) (C : Cache F r n) (i : Fin r) (e : Fin n) : Cache F r n :=
  let C' := C.push (C.prepare i e)
  if cap ≤ C'.history.length then C'.flush else C'

theorem Cache.insert_eval (C : Cache F r n) (cap : Nat) (i : Fin r) (e : Fin n) :
    (C.insert cap i e).eval = pivot C.eval i e := by
  dsimp only [Cache.insert]
  split <;> simp [C.push_eval]

theorem Cache.insert_room (C : Cache F r n) {cap : Nat} (hc : 0 < cap) (i : Fin r) (e : Fin n) :
    (C.insert cap i e).history.length < cap := by
  dsimp only [Cache.insert]
  split <;> simp_all

theorem Cache.insert_dict (C : Cache F r n) {A : Mat F r n} {basis : Fin r → Fin n}
    (h : Dictionary A basis C.eval) (cap : Nat) (i : Fin r) (e : Fin n)
    (hnz : C.eval i e ≠ 0) :
    Dictionary A (Function.update basis i e) (C.insert cap i e).eval := by
  rw [C.insert_eval]
  exact h.exchange hnz

/-- The first unread correction lies at position zero in its suffix.
There is no announced/future pivot in the recursion. -/
def accumulate : F → List F → List F → F
  | a, u :: us, v :: vs => accumulate (a + u*v) us vs
  | a, _, _ => a

theorem accumulate_formula (h : List (Outer F r n)) (a : F) (i : Fin r) (j : Fin n) :
    accumulate a (h.map fun o => o.u i) (h.map fun o => o.v j) =
      a + (h.map fun o => o.term i j).sum := by
  induction h generalizing a with
  | nil => simp [accumulate]
  | cons x xs ih => simp [accumulate, ih, Outer.term, add_assoc]

theorem Cache.scalar_query (C : Cache F r n) (i : Fin r) (j : Fin n) :
    accumulate (C.base i j) (C.history.map fun o => o.u i) (C.history.map fun o => o.v j) =
      C.eval i j :=
  accumulate_formula _ _ _ _

end WMI.PivotCache
