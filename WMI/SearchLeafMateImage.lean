import WMI.SearchLeafMateTape
import WMI.PivotRebaseKeys
import WMI.PivotTwinDualCold
import WMI.TwinDualPlace

/-! Connect the physical mate producer directly to the current signed
phase weights, endpoint prices, and chronological physical label map. -/
namespace WMI.Search.LeafCursor.MateTape
open WMI.RAM WMI.Contract WMI.Cost WMI.Cost.Trace WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.PivotCache WMI.PivotCache.TwinDual WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Book Engines)
open WMI.PivotCache.Rebase
variable {F : Type} [Field F] {b q r n H g h d i : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {s : State b} {hb : 2^H≤b}
  {B : Book F r n} {π : Bool→Fin (cols r n)≃Fin (cols r n)}
  {a : Problem F r n} {m : Match a d (i+1)} {z : Solver.Phase m}

def ground (j : ℕ) (h : j<n+r) : Solver.Ground n r :=
  finSumFinEquiv.symm ⟨j,h⟩

theorem ground_idx (j : ℕ) (h : j<n+r) : Prepare.idx (ground j h : Solver.Ground n r)=j := by
  have E (t : Solver.Ground n r) : Prepare.idx t=(finSumFinEquiv t).val := by
    cases t <;> rfl
  rw [E,ground,Equiv.apply_symm_apply]

noncomputable def values (B : Book F r n) (z : Solver.Phase m) (j : ℕ) : Value :=
  if h : j<n+r then
    let g : Solver.Ground n r := ground j h
    ⟨Labels.slot ((B.layout false).labels.symm (Seed.index r n (.inl g))),
      (round m).w g,⟨z.x (.inl g),0,false⟩,⟨-z.y (.inl g),0,false⟩⟩
  else ⟨0,0,⟨0,0,false⟩,⟨0,0,false⟩⟩

theorem matched_bit (O : Official B z) (j : ℕ) (h : j<n+r) :
    (values B z j).slot<r ↔ matched z.state (ground j h) := by
  unfold values
  rw [dite_eq_left h]
  let g : Solver.Ground n r := ground j h
  let l := (B.layout false).labels.symm (Seed.index r n (.inl g))
  change Labels.slot l<r ↔ matched z.state g
  have view (i : Fin r) :
      (B.layout false).labels (.inl i)=Seed.index r n (z.state.b₀ i) := by
    rw [←z.q.grid.left,←O.left.basic]
    rfl
  refine ⟨?_,?_⟩
  · intro lo
    have same := (B.layout false).labels.apply_symm_apply (Seed.index r n (.inl g))
    have eq : (B.layout false).labels l=Seed.index r n (.inl g) := same
    cases E : l with
    | inr u =>
      rw [E] at lo
      change r+u.val<r at lo
      omega
    | inl j =>
      rw [E,view] at eq
      exact ⟨j,(Seed.index r n).injective eq⟩
  · rintro ⟨j,h⟩
    have eq : l=.inl j := by
      unfold l
      rw [←h,←view,Equiv.symm_apply_apply]
    rw [eq]
    exact j.isLt

theorem real_input (A : TwinDual.Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb)
    (V : Rebase.Values m s) (K : Rebase.Marks z s)
    (gap : ∀ j : Solver.Ground n r, Signed.Fits b (z.x (.inl j)-(-z.y (.inl j))))
    (weight : ∀ j : Solver.Ground n r, Signed.Fits b ((round m).w j-1)) :
    Input s 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt
      (Rebase.keybase r n) (n+r) (values B z) := by
  intro j _ h
  rw [Nat.zero_add] at h ⊢
  let g : Solver.Ground n r := ground j h
  have u : Prepare.idx g=j := ground_idx j h
  have v : (Seed.index r n (.inl g)).val=j := u
  unfold values
  rw [dite_eq_left h]
  have ready := A.one false
  let l := (B.layout false).labels.symm (Seed.index r n (.inl g))
  have S : (B.layout false).labels l=Seed.index r n (.inl g) :=
    by unfold l; exact (B.layout false).labels.apply_symm_apply (Seed.index r n (.inl g))
  have a := ready.labels.inv l
  rw [S,v] at a
  have sFit := (Labels.slot_lt l).trans ((Nat.le_add_right _ _).trans_lt (A.room.planes false).xyy)
  have W := V.wt g
  have L := K.lp g
  have R := K.rp g
  rw [u] at W L R
  exact ⟨a,W,L,R,sFit,gap g,weight g⟩

end WMI.Search.LeafCursor.MateTape
