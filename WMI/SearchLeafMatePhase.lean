import WMI.SearchLeafMateBoot
import WMI.SearchTreeGate

/-! Exact physical classification for the leaf-mode consumer. -/
namespace WMI.Search.LeafCursor.MateTape
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.GX WMI.GX.Net WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache WMI.PivotCache.TwinDual WMI.PivotCache.Seed WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Book Engines)
variable {F : Type} [Field F] {b q r n H g h d i p : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {s : State b} {hb : 2^H≤b}
  {B : Book F r n} {π : Bool→Fin (cols r n)≃Fin (cols r n)}
  {a : Problem F r n} {m : Match a d (i+1)} {z : Solver.Phase m}
  {f : V (Solver.Ground n r) r → Bool}

theorem bits (O : Official B z) (T : Tape s 0 (cols r n) p r (n+r) (values B z)) :
    ∀ side v, s.mem (word b (p+2*z.p.tag v+side.toNat))=
      word b ((WMI.Search.Build.gate z side v).toNat) := by
  intro side v
  let j := (Seed.index r n v).val
  have ht : z.p.tag v=j := O.tags v
  have jlt : j<cols r n := (Seed.index r n v).isLt
  have X := T j jlt
  rw [Nat.zero_add] at X
  have eq : (values B z j).bit r (decide (j<n+r)) side=WMI.Search.Build.gate z side v := by
    cases hv : v with
    | inr k =>
      have ij : j=n+r+k.val := by rw [show j=(Seed.index r n v).val from rfl,hv];rfl
      have q : ¬ j<n+r := by omega
      simp [q,Value.bit,MateGate.gate,WMI.Search.Build.gate]
    | inl x =>
      have ij : j=Prepare.idx x := by rw [show j=(Seed.index r n v).val from rfl,hv];rfl
      have ax : (finSumFinEquiv x).val=Prepare.idx x := by cases x <;> rfl
      have q : j<n+r := by rw [ij,←ax];exact (finSumFinEquiv x).isLt
      have xeq : ground j q=x := by
        apply finSumFinEquiv.injective
        rw [ground,Equiv.apply_symm_apply]
        exact Fin.ext (ij.trans ax.symm)
      have ms := matched_bit O j q
      rw [xeq] at ms
      have msd : decide ((values B z j).slot<r)=decide (matched z.state x) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq] using ms
      simp only [Value.bit,WMI.Search.Build.gate,decide_eq_true q,msd]
      -- Unfold the weight and oriented prices, keeping the proved match bit.
      simp only [values,dite_eq_left q,xeq]
  rw [ht]
  cases side
  · simpa only [Bool.toNat_false,Nat.add_zero,eq] using X.1
  · simpa only [Bool.toNat_true,eq] using X.2

theorem phase_exec [DecidableEq F] (A : Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb)
    (ha : a.admissible d) (O : Official B z) (U : Stamp z)
    (V : Rebase.Values m s) (K : Edit.Initial z s (keybase r n) f) (base : s.reg 234=word b p)
    (R : Room b 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt (keybase r n) p r (n+r))
    (gap : ∀ j : Solver.Ground n r, Signed.Fits b (z.x (.inl j)-(-z.y (.inl j))))
    (weight : ∀ j : Solver.Ground n r, Signed.Fits b ((round m).w j-1)) :
    ∃ t k, Exec native s k t ∧ k≤37+36*cols r n ∧
      (∀ (side : Bool) v, t.mem (word b (p+2*z.p.tag v+side.toNat))=
        word b ((z.q.graph.mate side (z.p.tag v)).toNat)) ∧
      Frame s t p (2*cols r n) ∧
      (∀ j, Protected j → t.reg j=s.reg j) := by
  obtain ⟨t,k,E,fee,T,frame,saved⟩ :=
    run A.rows A.cols base (real_input A V (Marks.of_initial ha O U K) gap weight) R
  exact ⟨t,k,E,fee,fun i v => by rw [WMI.Search.Build.gate_exact]; exact bits O T i v,frame,saved⟩

end WMI.Search.LeafCursor.MateTape
