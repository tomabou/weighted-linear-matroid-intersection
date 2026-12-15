import WMI.CostWideSafety

/-!
# All-aspect exact semantic solution with one prior word-width factor

The same selected branch carries a realized cost ledger and certified
machine-width prices/clocks for every digit. This is still not the
instruction-level theorem: the central mutable fast controller and
profile constructor must be implemented at that width.
-/
namespace WMI.Cost.Summary
open WMI.RAM WMI.Contract WMI.GX.Solver WMI.Cost.Trace WMI.Cost.PriceWidth WMI.TensorPrune
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] {r n d q : ℕ} {a : Problem F r n}
variable {ha : a.admissible d}

inductive SafeSource (cut b : ℕ) : Record ha q → Prop where
  | scalar {h c logs} {paid : Billed a d cut c logs} :
      SafeBilled a d cut b paid → SafeSource cut b (.scalar h c)
  | packed {h h' c logs} {paid : Billed a d cut c logs} :
      SafeBilled a d cut b paid → SafeSource cut b (.packed h h' c)
  | wide {h h' c} :
      Wide.Semantic.SafeReduced a (profile a (Wide.Semantic.sorted a)) d cut b c →
      SafeSource cut b (.wide h h' (Wide.Semantic.sorted a) (Wide.Semantic.sorted_order a)
        (Wide.Semantic.sorted_mem a) c)

theorem realized_safe (ha : a.admissible d) (q cut : ℕ) (P : Program) (Q expo : ℕ)
    (hbits : d+6 ≤ expo) :
    ∃ R : Record ha q, SafeSource cut (wordBits (Cold.factor P Q d expo) n) R := by
  by_cases small : n ≤ r^(3*(q+4))
  · obtain ⟨logs,c,paid,safe,_⟩ := word_billed ha cut P Q expo hbits
    exact ⟨.scalar small c,.scalar (paid:=paid) safe⟩
  have long := lt_of_not_ge small
  by_cases mid : n.log2*n.log2 < r
  · obtain ⟨logs,c,paid,safe,_⟩ := word_billed ha cut P Q expo hbits
    exact ⟨.packed long mid c,.packed (paid:=paid) safe⟩
  · obtain ⟨c,safe,_,_⟩ := Wide.Semantic.word_profile ha
      (select_profile _ _ _ _ (Wide.Semantic.sorted_order a) (Wide.Semantic.sorted_mem a))
      (select_card _ _) cut P Q expo hbits 0 (by norm_num)
    exact ⟨.wide long (le_of_not_gt mid) _ _ _ c,.wide safe⟩

theorem semantic_word_uniform {ε : ℝ} (hε : 0 < ε) (d p q cut : ℕ)
    (P : Program) (Q expo : ℕ) (hbits : d+6 ≤ expo) :
    ∃ C : ℕ, 0 < C ∧ ∀ r n : ℕ, ∀ a : Problem F r n, ∀ ha : a.admissible d,
      ∃ R : Record ha q, SafeSource cut (wordBits (Cold.factor P Q d expo) n) R ∧
        a.correct R.output ∧
        R.charge p (min (ε/4) (1/2)) ≤ (C:ℝ) * n * (r:ℝ)^(3/2+ε) := by
  let η := min (ε/4) (1/2)
  have hη : 0 ≤ η := le_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hη'' : 2*η < ε := by
    have h := min_le_left (ε/4) (1/2)
    change η ≤ ε/4 at h
    linarith
  obtain ⟨C,hC,h⟩ := normalized (F:=F) hη hη' hη'' d p q
  refine ⟨C,hC,fun r n a ha => ?_⟩
  obtain ⟨R,src⟩ := realized_safe ha q cut P Q expo hbits
  exact ⟨R,src,h r n a ha R⟩

end
end WMI.Cost.Summary

