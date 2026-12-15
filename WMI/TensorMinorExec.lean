import WMI.TensorSelectLoop

/-! The actual row selector returns a physical row-index tape for an
invertible square minor, when the input columns are independent. -/
namespace WMI.TensorPrune.SelectLoop
open WMI.RAM WMI.PivotCache.Word WMI.TensorPrune.Eliminate

variable {F : Type} [Field F] [DecidableEq F] {b q d m : ℕ}

theorem minor_exec (e : F ≃ Fin q) {s : State b} {g : Geometry}
    (M : Matrix (Fin m) (Fin d) F) (hcol : LinearIndependent F M.col)
    (h : Setup (q:=q) (d:=d) s g 0 0 m)
    (gR : Room b q d g m) (room : m≤g.cap)
    (hm : Table e (·*·) s g.times) (hs : Table e (·-·) s g.minus)
    (hi : WMI.PivotCache.Append.Inverses e s g.inv)
    (hread : Read e s g M.row) :
    ∃ (t : State b) (k : ℕ) (p : Fin d → Fin m),
      Exec (command e) s k t ∧
      k≤ticks d g.cap m ∧ Frame s t g ∧ Function.Injective p ∧
      (∀ j : Fin d, t.mem (word b (g.out+j.val))=word b (p j).val) ∧
      t.reg 202=word b d ∧ (M.submatrix p id).det ≠ 0 := by
  classical
  obtain ⟨t,k,us,hE,hk,hf,htape,hdups,_,hc,hli,hspan⟩ :=
    run_exec e M.row h gR room hm hs hi hread
  have hd : us.length = d := by
    have h₁ : Module.finrank F (Submodule.span F (M.row '' (us.toFinset : Set (Fin m)))) = us.length := by
      rw [← Set.range_domRestrict]
      change Module.finrank F (Submodule.span F (Set.range (fun j : (us.toFinset : Set (Fin m)) =>
        M.row j))) = _
      rw [finrank_span_eq_card hli]
      rw [show Fintype.card (↑(us.toFinset : Set (Fin m)) : Type) = us.toFinset.card by
        exact Fintype.card_coe us.toFinset]
      exact List.toFinset_card_of_nodup hdups
    rw [hspan,← Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol,Fintype.card_fin] at h₁
    exact h₁.symm
  let p (j : Fin d) : Fin m := us[j.val]'(by simp [hd])
  have hp : Function.Injective p := by
    intro x y ex
    apply Fin.ext
    exact hdups.getElem_inj.mp ex
  let ρ (j : Fin d) : ↑(us.toFinset : Set (Fin m)) :=
    ⟨p j, List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hρ : Function.Injective ρ := fun _ _ h => hp (congrArg Subtype.val h)
  let MU := M.submatrix p id
  have hT : LinearIndependent F (Matrix.transpose MU).col := hli.comp ρ hρ
  have un : IsUnit (Matrix.transpose MU) :=
    Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hT)
  have hDet := isUnit_iff_ne_zero.mp ((Matrix.transpose MU).isUnit_iff_isUnit_det.mp un)
  refine ⟨t,k,p,hE,hk,hf,hp,?_,hd ▸ hc,?_⟩
  · intro j
    exact htape j.val (by simp [hd])
  · simpa only [Matrix.det_transpose] using hDet

theorem actual_minor (e : F ≃ Fin q) {s : State b} {g : Geometry}
    (M : Matrix (Fin m) (Fin d) F) (hcol : LinearIndependent F M.col)
    (h : Setup (q:=q) (d:=d) s g 0 0 m)
    (gR : Room b q d g m) (room : m≤g.cap)
    (hm : Table e (·*·) s g.times) (hs : Table e (·-·) s g.minus)
    (hi : WMI.PivotCache.Append.Inverses e s g.inv)
    (hread : Read e s g M.row) (pc : (command e).span<2^b) :
    ∃ (t : State b) (k : ℕ) (p : Fin d → Fin m),
      RAM.run (compile (command e)) k (word b 0) s = some t ∧
      k≤ticks d g.cap m+1 ∧ Frame s t g ∧ Function.Injective p ∧
      (∀ j : Fin d, t.mem (word b (g.out+j.val))=word b (p j).val) ∧
      t.reg 202=word b d ∧ (M.submatrix p id).det ≠ 0 := by
  obtain ⟨t,k,p,hE,hk,hh⟩ := minor_exec e M hcol h gR room hm hs hi hread
  exact ⟨t,k+1,p,hE.run_compile pc,by omega,hh⟩

end WMI.TensorPrune.SelectLoop
