import WMI.SearchCutoffExec

/-! # Exact size and order of the sparse basis subsequence -/
namespace WMI.Search.Cuts
open WMI.RAM
variable {b a p n l k q i j r d w g h u v m z : ℕ} {s t y : State b}
variable {xs : List Key} {records : Fin n → Key}

def pair (x : Key) := (x.side,x.slot)
def pairs (r : ℕ) := (List.finRange r).map (fun i => (false,i.val)) ++
    (List.finRange r).map (fun i => (true,i.val))

theorem nodup (r : ℕ) : (pairs r).Nodup := by
  rw [pairs,List.nodup_append]
  refine ⟨(List.nodup_finRange r).map ?_,(List.nodup_finRange r).map ?_,?_⟩
  · intro i j he
    exact Fin.ext (congrArg Prod.snd he)
  · intro i j he
    exact Fin.ext (congrArg Prod.snd he)
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem mem {x : Bool × ℕ} : x ∈ pairs r ↔ x.2<r := by
  rw [pairs,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h;exact i.isLt
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h;exact i.isLt
  · intro h
    rcases x with ⟨side,i⟩
    cases side
    · exact .inl (List.mem_map.mpr ⟨⟨i,h⟩,by simp,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨⟨i,h⟩,by simp,rfl⟩)

theorem exact_size (inj : Function.Injective (pair ∘ records))
    (cover : ∀ side, ∀ j : Fin r, ∃ i, pair (records i)=(side,j.val)) :
    (selected r (List.ofFn records)).length=r*2 := by
  let items := (List.ofFn records).filter (fun k => decide (k.slot<r))
  have nd : (items.map pair).Nodup := by
    change List.Pairwise (·≠·) _
    unfold items
    rw [List.pairwise_map,List.pairwise_filter,List.pairwise_ofFn]
    exact fun _ _ lt _ _ eq => (ne_of_lt lt) (inj eq)
  have eq : (items.map pair).Perm (pairs r) := by
    apply (List.perm_ext_iff_of_nodup nd (nodup r)).mpr
    intro x
    rw [mem,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hy).2
    · intro h
      obtain ⟨i,he⟩ := cover x.1 ⟨x.2,h⟩
      refine ⟨records i,List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩,he⟩
      apply decide_eq_true
      change (pair (records i)).2<r
      rw [he];exact h
  rw [selected,List.length_map]
  have len := eq.length_eq
  rw [List.length_map,pairs,List.length_append,List.length_map,List.length_map,List.length_finRange] at len
  exact len.trans (Nat.mul_two _).symm

theorem ordered (h : Monotone fun i => (records i).tier) :
    (cuts r (List.ofFn records)).Pairwise (·≤·) := by
  rw [cuts,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · induction count r with
    | zero => simp
    | succ i ih => simp only [List.replicate_succ,List.pairwise_cons,ih,and_true]
                   intro x hx;rw [(List.mem_replicate.mp hx).2]
  · rw [selected,List.pairwise_map,List.pairwise_filter,List.pairwise_ofFn]
    intro i j le _ _
    have e : (records i).tier≤(records j).tier := h le.le
    unfold Key.cut
    omega
  · intro a ha b _
    rw [(List.mem_replicate.mp ha).2]
    exact Nat.zero_le _

theorem covers (i : Fin n) (hi : (records i).slot<r) :
    (records i).cut ∈ cuts r (List.ofFn records) :=
  List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true hi⟩,rfl⟩))

end WMI.Search.Cuts
