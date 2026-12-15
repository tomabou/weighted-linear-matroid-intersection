import WMI.CostRadixSort

/-!
# Cold bytecode theorem for the signed stable sorter

Exactly one fixed instruction list per polynomial weight-bound degree.
The input is the ordinary cold image, no coefficient or key table in
memory and no a priori sort order. The machine only reads the original
dimensions and weights; source matrices occupy a framed region.
-/
namespace WMI.Cost.Radix
open WMI.RAM WMI.Contract WMI.Cold

theorem compiled {F : Type} [Field F] {q r n : ℕ}
    (e : F → Fin q) (a : Problem F r n) (d : ℕ) (hr : 0 < r) (hn : r ≤ n)
    (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d) :
    let p := compile (sortCode d)
    let b := wordBits (factor p q d (sortExponent d)) n
    let data := inputWords e a
    legalCode b p ∧ data.length < 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
      sortClocks n d+1 ≤ (150*d+201)*n ∧
      ∃ t ord, run p (sortClocks n d+1) (word b 0) (initial data) = some t ∧
        SortOutput (initial data) t a ord := by
  intro p b data
  obtain ⟨legal,len,space,values,_⟩ := uniform e a p d (sortExponent d) hn hw
  have he : d+6 ≤ sortExponent d := by unfold sortExponent;omega
  have hcap : scratch r n+(n+2)^(d+6) < 2^b :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) he) _) space
  have hs : 1 < scratch r n := by unfold scratch right left;omega
  let s := initial (b:=b) data
  have hinput : SortInput s a d := by
    refine ⟨?_,?_,?_,hw⟩
    · change word b (data[(word b 0).val]?.getD 0) = _
      rw [word_exact (by omega),(header e a).1]
      rfl
    · change word b (data[(word b 1).val]?.getD 0) = _
      rw [word_exact (by omega),(header e a).2]
      rfl
    · intro j
      have haddr : 2+j.val < scratch r n := by unfold scratch right left;omega
      change word b (data[(word b (2+j.val)).val]?.getD 0) = _
      rw [word_exact (by omega),weight_cell e a j]
      rfl
  obtain ⟨t,ord,ht,hordered⟩ := sort_execution hinput hr hn hcap
    (common_span p q d (sortExponent d) n le_rfl)
  have hspan : (sortCode d).span < 2^b := by
    have h := legal.1
    change (compile (sortCode d)).length < 2^b at h
    rw [compile_length] at h
    exact Nat.lt_of_succ_lt h
  have hlen : data.length < 2^b := len ▸ (Nat.le_add_right _ _).trans_lt space
  refine ⟨legal,hlen,values,?_,t,ord,ht.run_compile hspan,hordered⟩
  have h := sortClocks_le (hr.trans_le hn) d
  nlinarith

end WMI.Cost.Radix

