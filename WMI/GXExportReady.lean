import WMI.GXExportSafe

/-! # Both compact writes and transpose fit the same arena -/
namespace WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

theorem Safe.basic (R : Safe P Z b H) : 2*b ≤ 2^b ∧
    (n+r)+2^H < 2^b ∧ r+2^H < 2^b ∧ 0<b := by
  have hb := (Nat.two_pow_pos H).trans_le R.room.hB
  have bound : 2*b ≤ 2^b := by
    cases b with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have := Nat.lt_two_pow_self (n:=k)
      omega
  exact ⟨bound,R.transposition.xyz,R.transposition.xyy,hb⟩

theorem Safe.capacity (_R : Safe P Z b H) :
    (plan P r n b).base ≤ middle P r n b ∧
    middle P r n b ≤ tile P r n b ∧ tile P r n b ≤ high P r n b :=
  ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem Safe.left (R : Safe P Z b H) :
    Compact.Bound b (middle P r n b) ((plan P r n b).support false) q (2^H) r (n+r) := by
  have hL := Nat.two_pow_pos H
  obtain ⟨bound,ln,lr,hb⟩ := R.basic
  obtain ⟨h₁,h₂,h₃⟩ := R.capacity
  have m := R.both
  refine ⟨bound,Nat.two_pow_pos H,R.room.hB,by omega,
    (Rows.parts_le (Nat.two_pow_pos H)).trans_lt (by omega),
    R.target.trans (h₃.trans R.roomy.le),?_⟩
  omega

theorem Safe.right (R : Safe P Z b H) :
    Compact.Bound b (plan P r n b).base ((plan P r n b).support true) q (2^H) (n+r) r := by
  have hL := Nat.two_pow_pos H
  obtain ⟨bound,ln,lr,hb⟩ := R.basic
  obtain ⟨h₁,h₂,h₃⟩ := R.capacity
  exact ⟨bound,Nat.two_pow_pos H,R.room.hB,by omega,
    (Rows.parts_le (Nat.two_pow_pos H)).trans_lt (by omega),
    R.source.trans (h₂.trans (h₃.trans R.roomy.le)),R.both.2⟩

theorem realign (U : Stamp u)
    (hb : 0<b)
    (left : Compact.Full e t ((plan P r n b).support false) r (n+r) hb
      (fun i j => values u false j i))
    (right : Compact.Full e t ((plan P r n b).support true) (n+r) r hb
      (values u true)) : Support P u t := by
  have len : u.q.labels.length=n+r := by rw [U.labels,Solver.length]
  intro nd S
  let G := u.book nd S
  have eq : Form.rack G q (space P r n) = plan P r n b := by
    change Rack.Layout.mk u.q.labels.length r b q (space P r n) = _
    rw [len];rfl
  have pos (j : ℕ) (hj : j < u.q.labels.length) :
      finSumFinEquiv.symm (⟨j,by omega⟩ : Fin (n+r))=u.q.labels[j] := by
    have ht : (Solver.labels n r)[j]?=some u.q.labels[j] := by
      rw [←U.labels];exact List.getElem?_eq_getElem hj
    apply finSumFinEquiv.symm_apply_eq.mpr
    exact Fin.ext (Atlas.aligned_free ht).symm
  refine ⟨fun v => (e v).isLt,?_,?_⟩
  · intro i j hj
    have got := left i ⟨j,by change j < u.q.labels.length at hj;omega⟩
    change Enc _ _ _ _ (u.q.v₀.grid i (finSumFinEquiv.symm _)) at got
    rw [pos j hj] at got
    rw [eq];exact got
  · intro i hi j
    have got := right ⟨i,by change i < u.q.labels.length at hi;omega⟩ j
    change Enc _ _ _ _ (u.q.v₁.grid j (finSumFinEquiv.symm _)) at got
    rw [pos i hi] at got
    rw [eq];exact got

end WMI.PivotCache.Rebase.Register.Export
