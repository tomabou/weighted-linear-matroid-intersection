import WMI.TensorGatherBlock
import WMI.TensorMinorExec

/-! Keep the profile driver's pinned geometry and expose the actual gathered
scalar rectangle in the ABI used by native row selection. -/
namespace WMI.TensorPrune.GatherBridge
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge WMI.Cost.ProfileDriver
open WMI.PivotCache.Word
variable {b : ℕ} {s : State b}

def save : List Op :=
  [.mov 180 230,.mov 181 231,.mov 182 232,.mov 183 233,
    .mov 184 234,.mov 185 235,.mov 186 236,.mov 187 237]
def restore : List Op :=
  [.mov 230 180,.mov 231 181,.mov 232 182,.mov 233 183,
    .mov 234 184,.mov 235 185,.mov 236 186,.mov 237 187]
def protect (c : Cmd) : Cmd := .seq (block save) (.seq c (block restore))

theorem protect_exec {g : Layout} {c : Cmd} {t : State b} {k : ℕ}
    (H : Header g s) (he : Exec c (execute save s) k t)
    (h : ∀ z : Reg, 180≤z.val → z.val≤187 → Rows.saves z c=true) :
    ∃ u, Exec (protect c) s (8+k+8) u ∧ Header g u ∧ u.mem=t.mem := by
  have keep (z : Reg) (h₁ : 180≤z.val) (h₂ : z.val≤187) :
      t.reg z=(execute save s).reg z := Rows.saved he z (h z h₁ h₂)
  let u := execute restore t
  have hp : Exec (protect c) s (save.length+(k+restore.length)) u :=
    .seq (block_exec _ _) (.seq he (block_exec _ _))
  rw [show save.length=8 from rfl,show restore.length=8 from rfl,←Nat.add_assoc] at hp
  refine ⟨u,hp,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · exact (keep 180 (by decide) (by decide)).trans H.metadata
  · exact (keep 181 (by decide) (by decide)).trans H.tapes
  · exact (keep 182 (by decide) (by decide)).trans H.slots
  · exact (keep 183 (by decide) (by decide)).trans H.packets
  · exact (keep 184 (by decide) (by decide)).trans H.lanes
  · exact (keep 185 (by decide) (by decide)).trans H.width
  · exact (keep 186 (by decide) (by decide)).trans H.mask
  · exact (keep 187 (by decide) (by decide)).trans H.half

theorem gather_keeps (q : ℕ) {z : Reg}
    (hz : z.val < 200 ∨ (219<z.val ∧ z.val<230) ∨ 249<z.val) :
    Rows.saves z (GatherBlock.code q)=true := by
  have hg := GatherRow.keeps q (z:=z) (by omega)
  have hi := IndexPairs.keeps (z:=z) (by omega)
  have hn (r : Reg) (hr : 200≤r.val ∧ r.val≤219) : z≠r := by
    intro E
    rw [E] at hz
    omega
  simp [GatherBlock.code,GatherBlock.loop,GatherBlock.step,GatherBlock.prep,GatherBlock.next,
    block,Rows.saves,Rows.silent,hi,hg,hn 200 (by decide),hn 201 (by decide),hn 202 (by decide),
    hn 203 (by decide),hn 206 (by decide),hn 207 (by decide),hn 209 (by decide),
    hn 210 (by decide),hn 219 (by decide)]

theorem tape_cells {F : Type} [Field F] {q p : ℕ} (e : F ≃ Fin q)
    (xs : List F) (h : Tape s p (xs.map fun x => (e x).val)) :
    Cells e s p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

private theorem tape_split {p : ℕ} {xs ys : List ℕ} (h : Tape s p (xs++ys)) :
    Tape s p xs ∧ Tape s (p+xs.length) ys := by
  induction xs generalizing p with
  | nil => exact ⟨trivial,h⟩
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := ih h.2
    exact ⟨⟨h.1,h₁⟩,by simpa [Nat.add_assoc,Nat.add_comm 1] using h₂⟩

theorem scalar_rows {F : Type} [Field F] {q rows n src : ℕ} (e : F ≃ Fin q)
    (M : Fin rows → Fin n → F) (js : List (Fin n))
    (H : Tape s src ((List.ofFn M).flatMap fun X => js.map fun j => (e (X j)).val)) :
    ∀ i : Fin rows, Cells e s (src+i.val*js.length) (js.map (M i)) := by
  induction rows generalizing src with
  | zero => intro i; exact i.elim0
  | succ r ih =>
    rw [List.ofFn_succ,List.flatMap_cons] at H
    obtain ⟨h₀,h₁⟩ := tape_split H
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
      exact tape_cells e _ (by simpa only [List.map_map,Function.comp_def] using h₀)
    · simp only [List.length_map] at h₁
      have h := ih (fun k => M k.succ) h₁ j
      simpa only [Fin.val_succ,Nat.add_mul,Nat.one_mul,←Nat.add_assoc,Nat.add_right_comm] using h

def selection {n p : ℕ} {S : Finset (Fin n)}
    (T : OrderedTape s p S) (j : Fin T.indices.length) : Fin n :=
  ⟨T.indices.get j,T.represents.bound (List.get_mem _ _)⟩

theorem selection_mem {n p : ℕ} {S : Finset (Fin n)}
    (T : OrderedTape s p S) (j : Fin T.indices.length) : selection T j ∈ S := by
  obtain ⟨k,hk,he⟩ := (T.represents (T.indices.get j)).mp (List.get_mem _ _)
  have h : k=selection T j := Fin.ext he
  exact h ▸ hk

theorem selection_inj {n p : ℕ} {S : Finset (Fin n)}
    (T : OrderedTape s p S) : Function.Injective (selection T) := by
  intro i j h
  have hv : T.indices[i.val]=T.indices[j.val] := congrArg Fin.val h
  have hn : T.indices.Nodup := T.ordered.imp Nat.ne_of_lt
  exact Fin.ext (hn.getElem_inj.mp hv)

theorem selection_indices {n p : ℕ} {S : Finset (Fin n)}
    (T : OrderedTape s p S) : (List.ofFn (selection T)).map Fin.val = T.indices := by
  rw [List.map_ofFn]
  change List.ofFn T.indices.get = T.indices
  exact List.ofFn_get _

theorem selection_indep {F : Type} [Field F] {m n p : ℕ} {S : Finset (Fin n)}
    (T : OrderedTape s p S) (M : Matrix (Fin m) (Fin n) F)
    (hM : LinearIndepOn F M.col (S : Set (Fin n))) :
    LinearIndependent F (M.submatrix id (selection T)).col := by
  let f (j : Fin T.indices.length) : (S : Set (Fin n)) := ⟨selection T j,selection_mem T j⟩
  have hf : Function.Injective f := fun _ _ e => selection_inj T (congrArg Subtype.val e)
  exact hM.comp f hf

theorem for_selector {F : Type} [Field F] {q rows n p : ℕ}
    (e : F ≃ Fin q) (M : Matrix (Fin rows) (Fin n) F)
    {S : Finset (Fin n)} (T : OrderedTape s p S)
    (out : State b) (g : SelectLoop.Geometry)
    (H : Tape out g.source ((List.ofFn M).flatMap
      fun X => (List.ofFn (selection T)).map fun j => (e (X j)).val)) :
    SelectLoop.Read e out g (M.submatrix id (selection T)).row := by
  intro i
  have h := scalar_rows e M (List.ofFn (selection T)) H i
  change Cells e out (g.source+i.val*T.indices.length) (List.ofFn fun j => M i (selection T j))
  simpa only [List.length_ofFn,List.map_ofFn,Function.comp_def] using h

end WMI.TensorPrune.GatherBridge
