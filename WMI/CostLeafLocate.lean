import WMI.TensorLeaf
import WMI.PackedRows
import WMI.CostMergeTyped

/-! Structured execution interface for the actual TensorLeaf scan and
binary lane extraction, before compiling with an independent code
address bound. -/
namespace WMI.Cost.Leaf
open WMI.RAM WMI.Search.Lanes
open WMI.TensorPrune.Leaf (scan finish Located scan_exec first_exists)

theorem locate_exec {b base count jbits : ℕ} (s : State b)
    (hw : 1 < b) (space : base+count < 2^b)
    (hp : (s.reg 90).val = base) (hc : (s.reg 91).val = count)
    (hd : (s.reg 1).val = 2^jbits) (hd₁ : 2^jbits < b) (hd₂ : b ≤ 2^jbits*2) :
    ∃ k t, Exec (finish scan) s k t ∧
      k ≤ 6*count+9*(jbits+1)+12 ∧ Located s t base count := by
  have hcap : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  obtain ⟨k, u, he, hk, hr⟩ := scan_exec s hcap space hp hc
  obtain ⟨j, hj, hptr, hz, hout⟩ := hr.hit
  let v := execute [.mov 0 92, .mov 2 90] u
  have hv0 : v.reg 0 = u.reg 92 := rfl
  have hv1 : (v.reg 1).val = 2^jbits := by
    change (u.reg 1).val = _
    rw [hr.stride, hd]
  have hv2 : (v.reg 2).val = base+j := hptr
  by_cases has : j < count
  · rw [ite_eq_left has] at hout
    have hn : v.reg 0 ≠ word b 0 := hv0.symm ▸ hout.2
    obtain ⟨i, hi⟩ := first_exists _ hn
    let z := execute setup v
    have h14 : (z.reg 14).val = 0 := rfl
    have h15 : (z.reg 15).val = 1 := word_exact hcap
    have h13 : (z.reg 13).val = 2^jbits := hv1
    have first : First (z.reg 12) i := hi
    obtain ⟨t, runr, stable, pos⟩ := locate z i jbits hw h15 first
      (by rw [h14, Nat.zero_add]; exact hi.bound) h13 hd₁ (by have := hi.bound; omega)
    have hscan : Exec (finish scan) s (k+(2+(1+(4+(9*(jbits+1)+1))+1))) t :=
      .seq he (.seq (block_exec _ _) (.yes hn (.seq (block_exec _ _) runr)))
    refine ⟨_, t, hscan, by omega, ⟨stable.mem.trans hr.mem, ?_⟩⟩
    have h0 : t.reg 0 = v.reg 0 := stable.mask
    have h2 : t.reg 2 = v.reg 2 := stable.cursor
    refine ⟨j, hj, by rw [h2, hv2], hz, ?_⟩
    rw [ite_eq_left has, h0, pos, h14, Nat.zero_add]
    exact ⟨hv0.trans hout.1, hn, hi⟩
  · rw [ite_eq_right has] at hout
    have hvz : v.reg 0 = word b 0 := hv0.trans hout
    have hscan : Exec (finish scan) s (k+(2+(1+0))) v :=
      .seq he (.seq (block_exec _ _) (.no hvz .skip))
    exact ⟨_, v, hscan, by omega, ⟨hr.mem, j, hj, hv2, hz, by rw [ite_eq_right has]; exact hvz⟩⟩

theorem locate_saved (z : Reg) (h : 93 < z.val) :
    WMI.Packed.Rows.saves z (finish scan) = true := by
  let c : Cmd :=
    .seq (.seq (block [.lit 92 0, .lit 93 1])
      (.loop 91 (.seq (.op (.load 92 90))
        (.branch 92 (.op (.lit 91 0)) (block [.alu .add 90 90 93, .alu .sub 91 91 93])))))
      (.seq (block [.mov 0 92, .mov 2 90])
        (.branch 0 (.seq (block setup) (.loop 13 (block bisect))) .skip))
  change WMI.Packed.Rows.saves z c = true
  have neq (p : Reg) (hp : p.val ≤ 93) : z ≠ p := fun e => by rw [e] at h; omega
  simp [c, setup, bisect, block, WMI.Packed.Rows.saves, WMI.Packed.Rows.silent,
    neq 92 (by decide), neq 93 (by decide), neq 91 (by decide), neq 90 (by decide),
    neq 0 (by decide), neq 2 (by decide), neq 12 (by decide), neq 13 (by decide),
    neq 14 (by decide), neq 15 (by decide), neq 16 (by decide), neq 17 (by decide)]

end WMI.Cost.Leaf

