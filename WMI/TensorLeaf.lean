import WMI.SearchLanes
import Mathlib.Data.Nat.Find

/-! A charged leaf of the ordered profile on a row of packed support.
Support words encode nonzero columns; zero tail lanes are assumed. -/
namespace WMI.TensorPrune.Leaf

open WMI.RAM

private def step : List Op := [.alu .add 90 90 93, .alu .sub 91 91 93]

private def body : Cmd :=
  .seq (.op (.load 92 90)) (.branch 92 (.op (.lit 91 0)) (block step))

def scan : Cmd :=
  .seq (block [.lit 92 0, .lit 93 1]) (.loop 91 body)

structure Result {b : Nat} (s t : State b) (base count : Nat) : Prop where
  mem : t.mem = s.mem
  stride : t.reg 1 = s.reg 1
  stop : t.reg 91 = word b 0
  hit : ∃ j ≤ count, (t.reg 90).val = base+j ∧
    (∀ z < j, s.mem (word b (base+z)) = word b 0) ∧
    if j < count then
      t.reg 92 = s.mem (word b (base+j)) ∧ t.reg 92 ≠ word b 0
    else t.reg 92 = word b 0

private theorem loop {b base count : Nat} (s : State b)
    (hw : 1 < 2^b) (space : base+count < 2^b)
    (hp : (s.reg 90).val = base) (hc : (s.reg 91).val = count)
    (hm : s.reg 92 = word b 0) (ho : s.reg 93 = word b 1) :
    ∃ k t, Exec (.loop 91 body) s k t ∧ k ≤ 6*count+1 ∧ Result s t base count := by
  induction count generalizing base s with
  | zero =>
    have hz : s.reg 91 = word b 0 := Fin.ext (by simp [hc])
    exact ⟨1, s, .stop hz, by omega, ⟨rfl, rfl, hz, 0, by omega, by simpa using hp,
      by omega, by simpa using hm⟩⟩
  | succ n ih =>
    have hn : s.reg 91 ≠ word b 0 := by
      intro he
      have := congrArg Fin.val he
      simp [hc] at this
    let m := s.mem (s.reg 90)
    let u := s.put 92 m
    have haddr : s.reg 90 = word b base := Fin.ext (by rw [hp, word_exact (by omega)])
    have hu : u.reg 92 = m := by simp [u]
    by_cases he : m = word b 0
    · let v := execute step u
      have htake : Exec body s (1+(1+step.length)) v :=
        .seq .op (.no (by change u.reg 92 = _; rw [hu, he]) (block_exec _ _))
      have hvp : (v.reg 90).val = base+1 := by
        change (word b ((u.reg 90).val + (u.reg 93).val)).val = _
        change (word b ((s.reg 90).val + (s.reg 93).val)).val = _
        rw [hp, ho, word_exact hw, word_exact (by omega)]
      have hvc : (v.reg 91).val = n := by
        change (word b ((s.reg 91).val + 2^b - (s.reg 93).val)).val = _
        rw [hc, ho, word_exact hw]
        have eq : n+1+2^b-1 = 2^b+n := by omega
        rw [eq, word_val, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hvm : v.reg 92 = word b 0 := by
        change u.reg 92 = _
        rw [hu, he]
      obtain ⟨l, t, run, cost, hr⟩ := ih (base := base+1) v (by omega) hvp hvc hvm ho
      have hframe : v.mem = s.mem := rfl
      refine ⟨_, t, .more hn htake run, ?_, ⟨hr.mem.trans hframe, hr.stride, hr.stop, ?_⟩⟩
      · simp [step] at *; omega
      obtain ⟨j, hj, hptr, hskipped, hout⟩ := hr.hit
      refine ⟨j+1, by omega, by omega, ?_, ?_⟩
      · intro z hz
        cases z with
        | zero => simpa [m, haddr] using he
        | succ z => simpa only [hframe, Nat.add_assoc, Nat.add_comm 1 z] using hskipped z (by omega)
      · by_cases h : j < n
        · rw [ite_eq_left (by omega : j+1 < n+1)]
          rw [ite_eq_left h, hframe] at hout
          simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hout
        · rw [ite_eq_right (by omega : ¬j+1 < n+1)]
          rw [ite_eq_right h] at hout
          exact hout
    · let v := u.put 91 (word b 0)
      have htake : Exec body s (1+(1+1+1)) v :=
        .seq .op (.yes (by change u.reg 92 ≠ _; rw [hu]; exact he) .op)
      have hv : v.reg 91 = word b 0 := by simp [v]
      refine ⟨7, v, .more hn htake (.stop hv), by omega,
        ⟨rfl, rfl, hv, 0, by omega, by change (s.reg 90).val = base+0; simpa using hp, by omega, ?_⟩⟩
      rw [ite_eq_left (Nat.succ_pos n)]
      change m = s.mem (word b (base+0)) ∧ m ≠ word b 0
      exact ⟨by simp [m, haddr], he⟩

theorem scan_exec {b base count : Nat} (s : State b)
    (hw : 1 < 2^b) (space : base+count < 2^b)
    (hp : (s.reg 90).val = base) (hc : (s.reg 91).val = count) :
    ∃ k t, Exec scan s k t ∧ k ≤ 6*count+3 ∧ Result s t base count := by
  let u := execute [.lit 92 0, .lit 93 1] s
  obtain ⟨k, t, he, hk, hr⟩ := loop u hw space hp hc rfl rfl
  exact ⟨2+k, t, .seq (block_exec _ _) he, by omega, ⟨hr.mem, hr.stride, hr.stop, hr.hit⟩⟩

open WMI.Search.Lanes

theorem first_exists {b : Nat} (x : Word b) (hx : x ≠ word b 0) :
    ∃ j, First x j := by
  classical
  have h : ∃ j, x.val.testBit j = true := by
    apply Classical.byContradiction
    intro h
    apply hx
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    cases e : x.val.testBit j with
    | false => simp
    | true => exact False.elim (h ⟨j, e⟩)
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro i hi
  cases e : x.val.testBit i with
  | false => rfl
  | true => exact False.elim (Nat.find_min h hi e)

def finish (c : Cmd) : Cmd := .seq c
  (.seq (block [.mov 0 92, .mov 2 90]) (.branch 0 (.seq (block setup) (.loop 13 (block bisect))) .skip))

structure Located {b : Nat} (s t : State b) (base count : Nat) : Prop where
  mem : t.mem = s.mem
  hit : ∃ j ≤ count, (t.reg 2).val = base+j ∧
    (∀ z < j, s.mem (word b (base+z)) = word b 0) ∧
    if j < count then
      t.reg 0 = s.mem (word b (base+j)) ∧ t.reg 0 ≠ word b 0 ∧
        First (t.reg 0) (t.reg 14).val
    else t.reg 0 = word b 0

theorem compiled {b base count d : Nat} (s : State b)
    (hw : 1 < b) (space : base+count < 2^b)
    (hp : (s.reg 90).val = base) (hc : (s.reg 91).val = count)
    (hd : (s.reg 1).val = 2^d) (hd₁ : 2^d < b) (hd₂ : b ≤ 2^d*2)
    (codeFit : (finish scan).span < 2^b) :
    ∃ k t, run (compile (finish scan)) k (word b 0) s = some t ∧
      k ≤ 6*count+9*(d+1)+13 ∧ Located s t base count := by
  have hcap : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  obtain ⟨k, u, he, hk, hr⟩ := scan_exec s hcap space hp hc
  obtain ⟨j, hj, hptr, hz, hout⟩ := hr.hit
  let v := execute [.mov 0 92, .mov 2 90] u
  have hv0 : v.reg 0 = u.reg 92 := rfl
  have hv1 : (v.reg 1).val = 2^d := by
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
    have h13 : (z.reg 13).val = 2^d := hv1
    have first : First (z.reg 12) i := hi
    obtain ⟨t, runr, stable, pos⟩ := locate z i d hw h15 first
      (by rw [h14, Nat.zero_add]; exact hi.bound) h13 hd₁ (by have := hi.bound; omega)
    have hscan : Exec (finish scan) s (k+(2+(1+(4+(9*(d+1)+1))+1))) t :=
      .seq he (.seq (block_exec _ _) (.yes hn (.seq (block_exec _ _) runr)))
    refine ⟨_, t, hscan.run_compile codeFit, by omega, ⟨stable.mem.trans hr.mem, ?_⟩⟩
    have h0 : t.reg 0 = v.reg 0 := stable.mask
    have h2 : t.reg 2 = v.reg 2 := stable.cursor
    refine ⟨j, hj, by rw [h2, hv2], hz, ?_⟩
    rw [ite_eq_left has, h0, pos, h14, Nat.zero_add]
    exact ⟨hv0.trans hout.1, hn, hi⟩
  · rw [ite_eq_right has] at hout
    have hvz : v.reg 0 = word b 0 := hv0.trans hout
    have hscan : Exec (finish scan) s (k+(2+(1+0))) v :=
      .seq he (.seq (block_exec _ _) (.no hvz .skip))
    exact ⟨_, v, hscan.run_compile codeFit, by omega,
      ⟨hr.mem, j, hj, hv2, hz, by rw [ite_eq_right has]; exact hvz⟩⟩

end WMI.TensorPrune.Leaf
