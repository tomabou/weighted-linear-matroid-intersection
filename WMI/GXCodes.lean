import WMI.GXWaveNet

/-!
# Coding large price differences into short distance lanes

A live exchange has nonnegative slack, always *basic minus free*.
For that orientation we need only the basic quotient and its
predecessor, not both neighbours. Other quotients share a sentinel
larger than every rank. Equality and predecessor tests against a
basic code are exact even for negative prices.
-/
namespace WMI.GX.Net.Lane
open Finset

variable {r H P : ℕ} {x y : ℤ} {S : Finset ℤ}

def radix (r : ℕ) : ℕ := 2^((5*r+1).log2 + 1)

theorem radix_size (r : ℕ) : 5*r+1 < radix r ∧ radix r ≤ 2*(5*r+1) := by
  refine ⟨Nat.lt_log2_self,?_⟩
  rw [radix,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact Nat.log2_self_le (by omega)

def table (P : ℕ) (z : Fin r → ℤ) :=
  univ.biUnion fun i => ({z i / P, z i / P - 1} : Finset ℤ)

theorem table_size (P : ℕ) (z : Fin r → ℤ) : (table P z).card ≤ 2*r := by
  unfold table
  refine (card_biUnion_le_card_mul _ _ 2 ?_).trans (by simp [Nat.mul_comm])
  intro i _
  exact (card_insert_le _ _).trans (by simp)

theorem keys (P : ℕ) (z : Fin r → ℤ) (i : Fin r) :
    z i / P ∈ table P z ∧ z i / P - 1 ∈ table P z :=
  ⟨mem_biUnion.mpr ⟨i,mem_univ _,by simp⟩,mem_biUnion.mpr ⟨i,mem_univ _,by simp⟩⟩

def index (S : Finset ℤ) (v : ℤ) :=
  if v ∈ S then (S.filter (· < v)).card else S.card

theorem index_le (S : Finset ℤ) (x : ℤ) : index S x ≤ S.card := by
  unfold index
  split
  · exact card_filter_le _ _
  · exact le_rfl

theorem index_lt (hx : x ∈ S) : index S x < S.card := by
  rw [index,ite_eq_left hx]
  refine card_lt_card ⟨filter_subset _ _,?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h hx)).2

theorem index_strict (hx : x ∈ S) (hy : y ∈ S) (he : x < y) : index S x < index S y := by
  rw [index,index,ite_eq_left hx,ite_eq_left hy]
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨hm,hl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hm,hl.trans he⟩
  · intro h
    exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hx,he⟩))).2

theorem index_test (hx : x ∈ S) : index S x = index S y ↔ x = y := by
  refine ⟨fun h => ?_,congrArg (index S)⟩
  by_cases hy : y ∈ S
  · rcases lt_trichotomy x y with hl|he|hg
    · exact ((index_strict hx hy hl).ne h).elim
    · exact he
    · exact ((index_strict hy hx hg).ne h.symm).elim
  · rw [show index S y = S.card by simp [index,hy]] at h
    exact ((index_lt hx).ne h).elim

theorem index_prev (hx : x ∈ S) (hp : x-1 ∈ S) :
    index S x = index S y + 1 ↔ x-1 = y := by
  have he : S.filter (· < x) = insert (x-1) (S.filter (· < x-1)) := by
    ext z
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨hz,hl⟩
      by_cases h : z=x-1
      · exact .inl h
      · exact .inr ⟨hz,by omega⟩
    · rintro (rfl|⟨hz,hl⟩)
      · exact ⟨hp,by omega⟩
      · exact ⟨hz,by omega⟩
  have hn : index S x = index S (x-1) + 1 := by
    rw [index,index,ite_eq_left hx,ite_eq_left hp,he,card_insert_of_notMem]
    simp
  rw [hn,Nat.add_right_cancel_iff,index_test hp]

structure Code where
  key : ℕ
  low : ℕ

def low (P : ℕ) (x : ℤ) := (x % P).toNat

def encode (S : Finset ℤ) (P : ℕ) (x : ℤ) : Code :=
  ⟨index S (x/P),low P x⟩

theorem low_spec (hp : 0 < P) (x : ℤ) :
    low P x < P ∧ (P:ℤ)*(x/P) + low P x = x := by
  have hp' : 0 < (P:ℤ) := by omega
  have hh := Int.emod_nonneg x hp'.ne'
  have hu := Int.emod_lt_of_pos x hp'
  unfold low
  rw [Int.toNat_of_nonneg hh]
  exact ⟨by omega,by rw [add_comm,Int.emod_add_mul_ediv]⟩

def gap (H P : ℕ) (A B : Code) :=
  if A.key = B.key then min H (A.low - B.low)
  else if A.key = B.key+1 then min H (A.low + P - B.low) else H

theorem gap_exact (hp : 0 < P) (hH : H ≤ P) (hx : x/P ∈ S) (hb : x/P-1 ∈ S)
    (hxy : y ≤ x) :
    gap H P (encode S P x) (encode S P y) = min H (x-y).toNat := by
  obtain ⟨hlx,ex⟩ := low_spec hp x
  obtain ⟨hly,ey⟩ := low_spec hp y
  have hp' : 0 < (P:ℤ) := by omega
  simp only [gap,encode,index_test hx,index_prev hx hb]
  split
  next h =>
    rw [h] at ex
    omega
  next h =>
    split
    next he =>
      rw [←he,mul_sub,mul_one] at ey
      omega
    next he =>
      have hq := Int.ediv_le_ediv hp' hxy
      have hg : y/(P:ℤ)+2 ≤ x/P := by omega
      have hm := mul_le_mul_of_nonneg_left hg hp'.le
      rw [mul_add] at hm
      omega

theorem code_size (z : Fin r → ℤ) (x : ℤ) :
    let c := encode (table (radix r) z) (radix r) x
    c.key ≤ 2*r ∧ c.low < 2*(5*r+1) := by
  obtain ⟨hl,hu⟩ := radix_size r
  exact ⟨(index_le _ _).trans (table_size _ _),
    ((low_spec (by omega : 0 < radix r) x).1.trans_le hu)⟩

def delta (z : Fin r → ℤ) (i : Fin r) (x : ℤ) :=
  let code := encode (table (radix r) z) (radix r)
  gap (5*r+1) (radix r) (code (z i)) (code x)

theorem delta_eq (z : Fin r → ℤ) (i : Fin r) (hx : x ≤ z i) :
    delta z i x = min (5*r+1) (z i - x).toNat := by
  have hp := (radix_size r).1
  obtain ⟨ha,hb⟩ := keys (radix r) z i
  exact gap_exact (by omega) hp.le ha hb hx

end WMI.GX.Net.Lane
