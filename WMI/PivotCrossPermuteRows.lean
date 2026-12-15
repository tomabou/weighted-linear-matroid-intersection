import WMI.PivotCrossPermute
import WMI.StepPriorityRows
import WMI.StepBasisInstall

/-! An independent view of the dictionary in frozen physical row order.
It does not alter the logical GX slot numbering: when maintaining this
view use the inverse row map on the leaving slot and the ordinary
permanent-column map on the entering label. -/
namespace WMI.PivotCache.CrossBlock
open WMI.PivotCache
variable {F : Type} [Field F] {r n : ℕ}
variable (R : Fin r ≃ Fin r) (P : Fin n ≃ Fin n) (C : Cache F r n)

def permuteAxes : Cache F r n := pull R (fun j => some (P j)) C

@[simp] theorem axes_base (i : Fin r) (j : Fin n) :
    (permuteAxes R P C).base i j=C.base (R i) (P j) := rfl

@[simp] theorem axes_eval (i : Fin r) (j : Fin n) :
    (permuteAxes R P C).eval i j=C.eval (R i) (P j) :=
  pull_eval R (fun j => some (P j)) i j

@[simp] theorem axes_length : (permuteAxes R P C).history.length=C.history.length :=
  pull_length R (fun j => some (P j))

def axesOuter (o : Outer F r n) : Outer F r n := ⟨o.u ∘ R,fun j => o.v (P j)⟩

theorem axes_push (o : Outer F r n) :
    permuteAxes R P (C.push o)=(permuteAxes R P C).push (axesOuter R P o) := by
  simp only [permuteAxes,Cache.push,pull,List.map_append,List.map_cons,List.map_nil]
  rfl

theorem axes_prepare (i : Fin r) (j : Fin n) :
    axesOuter R P (C.prepare (R i) (P j))=(permuteAxes R P C).prepare i j := by
  simp only [axesOuter,Cache.prepare,Outer.mk.injEq]
  constructor
  · funext v
    change ((if R v=R i then 1 else 0)-C.eval (R v) (P j))/C.eval (R i) (P j) = _
    by_cases h : v=i
    · subst v; simp only [ite_true,axes_eval]
    · simp only [ite_eq_right h,ite_eq_right (R.injective.ne h),axes_eval]
  · funext y
    exact (axes_eval R P C i y).symm

theorem axes_pivot (i : Fin r) (j : Fin n) :
    permuteAxes R P (C.push (C.prepare (R i) (P j)))=
      (permuteAxes R P C).push ((permuteAxes R P C).prepare i j) := by
  rw [axes_push,axes_prepare]

theorem axes_flush :
    permuteAxes R P C.flush = (permuteAxes R P C).flush := by
  have hb : (permuteAxes R P C.flush).base = ((permuteAxes R P C).flush).base := by
    ext i j
    rw [axes_base]
    change (C.base+C.left*C.right) (R i) (P j) =
      ((permuteAxes R P C).base+(permuteAxes R P C).left*(permuteAxes R P C).right) i j
    rw [← C.product,← (permuteAxes R P C).product,axes_eval]
  have hd : (permuteAxes R P C.flush).history=((permuteAxes R P C).flush).history := rfl
  cases h : permuteAxes R P C.flush with
  | mk a as =>
    cases h' : (permuteAxes R P C).flush with
    | mk d ds =>
      rw [h,h'] at hb hd
      simp only [Cache.mk.injEq]
      exact ⟨hb,hd⟩

end WMI.PivotCache.CrossBlock

namespace WMI.StepTranspose.BasisInstall
open WMI.RAM WMI.Packed WMI.PivotCache
variable {F : Type} {r n b H q src dst fr cr : ℕ} {s : State b}

/-- Feed the actual frozen row map into the packed transfer, without
conflating old logical rows with their new physical positions. -/
theorem indexed_rows (e : F ≃ Fin q) (ρ : Equiv.Perm (Fin r)) (hb : 2^H≤b)
    (M : Fin r → Fin n → F)
    (A : IndexCopy.RectArgs s q src fr cr (Rows.stride n q (2^H)) q dst r
      (Rows.parts n (2^H)))
    (R : IndexCopy.RectRoom b q src fr cr (Rows.stride n q (2^H)) q dst r
      (Rows.parts n (2^H)) (PriorityRows.ids ρ) id)
    (map : Position.Forward s fr ρ) (id : IndexCopy.Index s cr (Rows.parts n (2^H)) id)
    (I : Planes.FieldImage e s src H r n hb M) :
    ∃ t, Exec PriorityRows.command s (PriorityRows.ticks q H r n) t ∧
      Gather.Outside s t dst (r*(Rows.parts n (2^H)*q)) ∧
      Planes.FieldImage e t dst H r n hb (fun i j => M (ρ i) j) := by
  have mapped : IndexCopy.Index s fr r (PriorityRows.ids ρ) := by
    intro i hi
    simpa only [PriorityRows.ids,dite_eq_left hi] using map ⟨i,hi⟩
  exact PriorityRows.exec e ρ hb M A R mapped id I

end WMI.StepTranspose.BasisInstall
