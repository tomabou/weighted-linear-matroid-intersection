import WMI.PivotTwinDualQueue

/-! Payment on the same chronological replay that produced the Word-RAM
trace. The number of executed dense refreshes is an exact quotient. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Packed WMI.Cost WMI.GX
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] {q r n H g h d : ℕ}
  {e : F ≃ Fin q} {B T : Book F r n} {η : ℝ}
  {P : Engines e η g h} {Z : Layout r n}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

def unit (_P : Engines e η g h) (r n H d : ℕ) : ℕ :=
  2*d+53+ReverseEager.pivotUnit q g r (cols r n) H+ReverseEager.pivotUnit q h r (cols r n) H

noncomputable def dues (P : Engines e η g h) (r n H : ℕ) (x : Bool) : ℝ :=
  ReverseEager.flushUnit q (side g h x) r (cols r n) H (P.D x) η

def liveCount (B : Book F r n) (x : Bool) := (B.cache x).history.length

theorem advance_own (B : Book F r n) (x : Bool) (i : Fin r) (j : Fin (n+r)) :
    (B.advance x i j).cache x =
      Bank.afterLimit ((B.cache x).push ((B.cache x).prepare i ((B.layout x).free j))) := by
  rw [Book.advance,Book.limit_count]
  simp [Book.exchange,Book.put]

theorem pair_count (B : Book F r n) (i i' : Fin r) (j j' : Fin (n+r)) (x : Bool) :
    liveCount ((B.advance false i j).advance true i' j') x =
      Bank.residue (blockSize r) (liveCount B x) := by
  unfold liveCount
  cases x
  · rw [Book.untouched _ (by decide : false≠true),advance_own,Bank.pushed_count]
  · rw [advance_own,Book.untouched _ (by decide : true≠false),
      Book.stays _ (by decide : true≠false),Bank.pushed_count]

theorem Replay.bill {k : ℕ} (A : Replay P σ τ Z H d B ms ns T k) (hr : 0<r) (sl : B.slack) :
    ∃ f₀ f₁,
      Bank.Counter (blockSize r) (liveCount B false+ms.length) f₀ (liveCount T false) ∧
      Bank.Counter (blockSize r) (liveCount B true+ms.length) f₁ (liveCount T true) ∧
      (k:ℝ)≤1+(ms.length:ℝ)*unit P r n H d+f₀*dues P r n H false+f₁*dues P r n H true := by
  induction A with
  | done B =>
    refine ⟨0,0,⟨sl false,by simp⟩,⟨sl true,by simp⟩,?_⟩
    simp
  | @more B T i j k ms ns l z sl' p₀ p₁ tail ih =>
    let S := (B.advance false l.g (σ l.h)).advance true z.h (τ z.g)
    have count (x : Bool) : liveCount S x = Bank.residue (blockSize r) (liveCount B x) :=
      pair_count B l.g z.h (σ l.h) (τ z.g) x
    have initial (x : Bool) : Bank.Counter (blockSize r) (liveCount B x) 0 (liveCount B x) :=
      ⟨sl' x,by simp⟩
    have left := (initial false).advance
    have right := (initial true).advance
    have slS : S.slack := by
      intro x
      change liveCount S x<_
      rw [count]
      exact ((initial x).advance).rem_lt
    obtain ⟨f₀,f₁,c₀,c₁,bill⟩ := ih slS
    have cap₀ : Bank.Counter (blockSize r) (liveCount B false+(l::ms).length)
        (f₀+Bank.fires (blockSize r) (liveCount B false)) (liveCount T false) := by
      refine ⟨c₀.rem_lt,?_⟩
      have atS := c₀.exact_count
      change liveCount S false+ms.length=_ at atS
      rw [count] at atS
      have a := left.exact_count
      rw [Nat.zero_add] at a
      simp only [List.length_cons,Nat.add_mul]
      omega
    have cap₁ : Bank.Counter (blockSize r) (liveCount B true+(l::ms).length)
        (f₁+Bank.fires (blockSize r) (liveCount B true)) (liveCount T true) := by
      refine ⟨c₁.rem_lt,?_⟩
      have atS := c₁.exact_count
      change liveCount S true+ms.length=_ at atS
      rw [count] at atS
      have a := right.exact_count
      rw [Nat.zero_add] at a
      simp only [List.length_cons,Nat.add_mul]
      omega
    have p := ReverseEager.pivot_due (C:=B.cache false) hr (sl' false)
      ((B.layout false).free (σ l.h)).isLt (((Z.data false).perm.symm) ((B.layout false).free (σ l.h))).isLt p₀
    have q' := ReverseEager.pivot_due (C:=B.cache true) hr (sl' true)
      ((B.layout true).free (τ z.g)).isLt (((Z.data true).perm.symm) ((B.layout true).free (τ z.g))).isLt p₁
    refine ⟨_,_,cap₀,cap₁,?_⟩
    unfold changeBill liveCount dues unit at *
    simp only [side,ite_eq_left,ite_eq_right,Bool.false_eq_true,not_false_eq_true,
      List.length_cons] at *
    push_cast at p q' bill ⊢
    linarith only [p,q',bill]

theorem Replay.quotient {k : ℕ} (A : Replay P σ τ Z H d B ms ns T k) (hr : 0<r) (sl : B.slack) :
    (k:ℝ)≤1+(ms.length:ℝ)*unit P r n H d+
      ((liveCount B false+ms.length)/blockSize r:ℕ)*dues P r n H false+
      ((liveCount B true+ms.length)/blockSize r:ℕ)*dues P r n H true := by
  obtain ⟨a,b,A',B',h⟩ := A.bill hr sl
  simpa only [A'.div,B'.div] using h

end WMI.PivotCache.TwinDual
