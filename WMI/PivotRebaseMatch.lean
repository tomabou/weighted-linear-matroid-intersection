import WMI.PivotRebaseBank
import WMI.PivotRebaseTags

/-!
# The same numerical coordinates on both sides of a scale boundary

Restrict the completed dictionaries to the ordinary ground set, keep
those columns in place, and append the fresh singleton identities.
The only change to the slot maps is their independent identity reset.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.GX WMI.GX.Net.Priority

variable {F : Type} [Field F] {b q r n g h d i k p y : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}

noncomputable def data (m : Match a d i) (x : Bool) :=
  (GX.pad (if x then m.A₁ else m.A₀)).submatrix id (Seed.index r n).symm

noncomputable def book (m : Match a d i) : Book F r n :=
  ⟨fun x => empty (data m x), fun x => ⟨SlotsInit.order r (n+r),data m x⟩⟩

theorem fresh (m : Match a d i) (x : Bool) : Identity (data m x) := by
  intro i j
  change GX.pad (if x then m.A₁ else m.A₀) i
    ((Seed.index r n).symm (Seed.index r n (.inr j))) = _
  rw [Equiv.symm_apply_apply]
  simp [GX.pad, Matrix.one_apply,Fin.ext_iff]

theorem stable (m : Match a d i) (x : Bool) : ((book m).cache x).eval=((book m).layout x).A := by
  ext i j
  simp [Cache.eval,book,empty]

private theorem arrays_mpr {w z : Fin n ⊕ Fin r → ℤ} (h : w = z)
    (u : GX.Perfect (GX.pad a.left) (GX.pad a.right) z) :
    ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr u).A₀=u.A₀ ∧
    ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr u).A₁=u.A₁ := by
  cases h
  exact ⟨rfl,rfl⟩

theorem finish {out : Solver.Phase m} (full : out.state.deficit=0) :
    (Solver.close m out full).A₀=out.state.A₀.submatrix id Sum.inl ∧
    (Solver.close m out full).A₁=out.state.A₁.submatrix id Sum.inl := by
  exact arrays_mpr (a:=a) (round_goal m).symm (out.q.hp.finish full)

theorem carried {out : Solver.Phase m} {B : Book F r n}
    (H : Present e B s hb g h)
    (A : Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B out)
    (clean : B.Empty) (full : out.state.deficit=0) (x : Bool) :
    Seeded (B.cache x) (data (Solver.close m out full) x) := by
  have he : (B.cache x).history=[] := List.length_eq_zero_iff.mp (clean x)
  refine ⟨he,?_⟩
  intro row j hj
  have ht : (B.cache x).base = (B.layout x).A := by
    rw [← H.current]
    ext i k
    simp [Cache.eval,he]
  have eq := (Seed.index r n).apply_symm_apply j
  generalize (Seed.index r n).symm j=z at eq
  cases z with
  | inr i =>
    have hz : n+r+i.val=j.val := congrArg Fin.val eq
    omega
  | inl a =>
    rw [ht,←eq]
    unfold data
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply]
    have ha := finish (m:=m) (out:=out) full
    cases x
    · rw [A.left.field,out.q.grid.mat₀,ha.1]
      rfl
    · rw [A.right.field,out.q.grid.mat₁,ha.2]
      rfl

theorem aligned (ha : a.admissible d) (m : Match a d (i+1)) :
    Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv
      (book m) (boot (round m) Solver.cover 0) := by
  refine ⟨Search.SeedRAM.ColdStart.tags ha,⟨fun i => SlotsInit.copy i,fun j => SlotsInit.label j,?_⟩,
    ⟨fun i => SlotsInit.copy i,fun j => SlotsInit.label j,?_⟩⟩
  · intro i j
    change (round m).initial.A₀ i ((Seed.index r n).symm (Seed.index r n j)) = _
    rw [Equiv.symm_apply_apply];rfl
  · intro i j
    change (round m).initial.A₁ i ((Seed.index r n).symm (Seed.index r n j)) = _
    rw [Equiv.symm_apply_apply];rfl

end WMI.PivotCache.Rebase
