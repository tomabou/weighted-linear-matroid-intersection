import WMI.GXStatic

/-!
# Independence of wave boundaries from the physical scan order

Within a wave all row sources have the same settled distance. An
arbitrary permutation of each wave preserves the exact updated
distance array, not just the final optimum. No such commutation is
used between two different waves.
-/
namespace WMI.GX.Dist.Wave

variable {U : Type} [DecidableEq U] {d g : U → ℕ} {fs gs : List (Edge U)}
variable {vs us : List U} {adj : Dial.Adjacency U} {H k : ℕ} {m : Mark U}

theorem bound (hd : ∀ u, g u ≤ d u) (closed : ∀ e ∈ gs, g e.dst ≤ g e.src + e.len) :
    ∀ u, g u ≤ sweep gs d u := by
  induction gs generalizing d with
  | nil => exact hd
  | cons e gs ih =>
    apply ih (d:=relax d e) _ (fun a ha => closed a (by simp [ha]))
    intro u
    by_cases he : u=e.dst
    · subst u
      rw [relax,Function.update_self]
      exact le_min (hd _) ((closed e (by simp)).trans (Nat.add_le_add_right (hd _) _))
    · rw [relax,Function.update_of_ne he]
      exact hd _

theorem ordered_le (sub : gs ⊆ fs) (time : ∀ e ∈ fs, d e.src = k) :
    ∀ u, sweep fs d u ≤ sweep gs d u := by
  apply bound (sweep_le _ _)
  intro e he
  have hv := time e (sub he)
  have hl := floor (k:=k) (d:=d) (fs:=fs) (fun a ha => (time a ha).ge) e.src
  rw [min_eq_left hv.le] at hl
  exact (sweep_edge d e (sub he)).trans (Nat.add_le_add_right hl _)

theorem commute (same : ∀ e, e ∈ fs ↔ e ∈ gs) (time : ∀ e ∈ fs, d e.src = k) :
    sweep fs d = sweep gs d := by
  funext u
  exact le_antisymm (ordered_le (fun _ h => (same _).mpr h) time u)
    (ordered_le (fun _ h => (same _).mp h) (fun e he => time e ((same e).mpr he)) u)

theorem agrees (ord : vs.Perm us) (src : ∀ v, ∀ e ∈ adj v, e.src = v)
    (H : ℕ) (m : Mark U) : batch H vs adj m = batch H us adj m := by
  have pr : (front vs m).Perm (front us m) := ord.filter _
  have same (e) : e ∈ (front vs m).flatMap adj ↔ e ∈ (front us m).flatMap adj := by
    simp only [List.mem_flatMap,pr.mem_iff]
  have eq : sweep (((front vs m).flatMap adj).map (truncate H)) m.label =
      sweep (((front us m).flatMap adj).map (truncate H)) m.label := by
    apply commute (k:=m.time)
    · intro e
      simp only [List.mem_map,same]
    · intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp ha
      change m.label a.src = _
      rw [src _ _ h]
      exact (of_decide_eq_true (List.mem_filter.mp hv).2).2
  have hs : (front vs m).toFinset = (front us m).toFinset := by
    ext v
    simp [pr.mem_iff]
  unfold truncate at eq
  simp only [batch,eq,hs]

theorem reorder (ord : vs.Perm us) (src : ∀ v, ∀ e ∈ adj v, e.src = v)
    (fuel H : ℕ) (m : Mark U) :
    let a := flow H vs adj fuel m
    let b := flow H us adj fuel m
    a.2 = b.2 ∧ List.Forall₂ List.Perm a.1 b.1 := by
  induction fuel generalizing m with
  | zero => exact ⟨rfl,.nil⟩
  | succ fuel ih =>
    have pr : (front vs m).Perm (front us m) := ord.filter _
    have empty : front vs m = [] ↔ front us m = [] := by
      constructor
      · intro h
        exact List.length_eq_zero_iff.mp (by rw [←pr.length_eq,h];rfl)
      · intro h
        exact List.length_eq_zero_iff.mp (by rw [pr.length_eq,h];rfl)
    rw [flow,flow]
    split
    · simp only [empty,agrees ord src]
      exact ⟨(ih _).1,.cons pr (ih _).2⟩
    · exact ⟨rfl,.nil⟩

omit [DecidableEq U] in
theorem merged {as bs : List (List U)} (h : List.Forall₂ List.Perm as bs) :
    as.length = bs.length ∧ as.flatten.Perm bs.flatten := by
  induction h with
  | nil => exact ⟨rfl,List.Perm.refl _⟩
  | cons p _ ih =>
    rw [List.length_cons,List.length_cons,List.flatten_cons,List.flatten_cons]
    exact ⟨congrArg Nat.succ ih.1,p.append ih.2⟩

end WMI.GX.Dist.Wave
