import WMI.GXFrontWrite
import Mathlib.Data.List.Sort

/-!
# The compact stream is the exact ordered frontier

The result is stronger than set equality. Indexing the input directory
in the actual emitted order gives the precise sequence of semantic row
activations, including the order of vertices sharing a packet.
-/
namespace WMI.GX.Bits.Front.Emit
open WMI.RAM WMI.Search.Lanes WMI.GX.Net.Lane WMI.GX.Dist

variable {b k a off j : ℕ} {s : State b}
variable {V : Type} [DecidableEq V] {vs : List V} {m : Wave.Mark V}

theorem present (x : Word b) (j : ℕ) :
    j ∈ indices x ↔ ∃ i : Fin b, i.val = j ∧ bit x i = true := by
  constructor
  · intro h
    have ⟨lt,t⟩ := List.mem_filter.mp h
    exact ⟨⟨j,List.mem_range.mp lt⟩,rfl,t⟩
  · rintro ⟨i,rfl,h⟩
    exact (full x).bit _ |>.mp h

theorem mem_positions (s : State b) (a off k j : ℕ) :
    j ∈ positions s a off k ↔ ∃ l < k, ∃ i : Fin b, off + l*b + i.val = j ∧
      bit (s.mem (word b (a+2*l))) i = true := by
  induction k generalizing a off with
  | zero => simp [positions]
  | succ k ih =>
    rw [positions,List.mem_append,ih,List.mem_map]
    constructor
    · rintro (⟨n,hn,he⟩ | ⟨l,hl,i,he,h⟩)
      · obtain ⟨i,rfl,hi⟩ := (present _ _).mp hn
        exact ⟨0,Nat.succ_pos _,i,by rw [Nat.zero_mul,Nat.add_zero];exact he,hi⟩
      · refine ⟨l+1,Nat.succ_lt_succ hl,i,by rw [Nat.succ_mul];omega,?_⟩
        rw [show a+2*(l+1)=a+2+2*l by omega]
        exact h
    · rintro ⟨l,hl,i,he,h⟩
      cases l with
      | zero =>
        rw [Nat.zero_mul,Nat.add_zero] at he
        exact .inl ⟨i.val,(present _ _).mpr ⟨i,rfl,h⟩,he⟩
      | succ l =>
        rw [Nat.succ_mul] at he
        rw [show a+2*(l+1)=a+2+2*l by omega] at h
        exact .inr ⟨l,by omega,i,by omega,h⟩

theorem ordered (s : State b) (a off k : ℕ) :
    (positions s a off k).Pairwise (· < ·) := by
  induction k generalizing a off with
  | zero => simp [positions]
  | succ k ih =>
    rw [positions,List.pairwise_append]
    refine ⟨?_,ih _ _,?_⟩
    · exact ((full (s.mem (word b a))).increasing).map (off+·)
        (fun _ _ lt => Nat.add_lt_add_left lt _)
    · intro x hx y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,rfl,_⟩ := (present _ _).mp hj
      obtain ⟨l,_,i',rfl,_⟩ := (mem_positions _ _ _ _ _).mp hy
      omega

def keys (vs : List V) (m : Wave.Mark V) : List ℕ :=
  (List.range vs.length).filter ((fun x : Option V => x.any fun v => decide (Wave.Ready m v)) ∘
    (fun j => vs[j]?))

theorem lookup (vs : List V) (m : Wave.Mark V) :
    (keys vs m).map (fun j => vs[j]?) = (Wave.front vs m).map some := by
  have h : (List.range vs.length).map (fun j => vs[j]?) = vs.map some := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_map,List.length_range] at hi
      simp [List.getElem?_eq_getElem hi]
  rw [keys,←List.filter_map,h,List.filter_map]
  rfl

theorem length_keys (vs : List V) (m : Wave.Mark V) :
    (keys vs m).length = (Wave.front vs m).length := by
  simpa using congrArg List.length (lookup vs m)

theorem mem_keys (vs : List V) (m : Wave.Mark V) (j : ℕ) :
    j ∈ keys vs m ↔ ∃ v, vs[j]? = some v ∧ Wave.Ready m v := by
  rw [keys,List.mem_filter,List.mem_range,Function.comp_apply]
  by_cases hj : j < vs.length
  · simp [hj]
  · simp [hj]

theorem exact_order (h : Output s vs m a (packets vs.length b)) (hb : 0 < b) :
    positions s (a+1) 0 (packets vs.length b) = keys vs m := by
  apply (ordered _ _ _ _).eq_of_mem_iff (List.Pairwise.filter _ List.pairwise_lt_range)
  intro j
  rw [mem_positions,←keys,mem_keys]
  constructor
  · rintro ⟨l,hl,i,rfl,hi⟩
    rw [show a+1+2*l=a+2*l+1 by omega] at hi
    rw [Nat.zero_add]
    exact (h.front l hl i).mp hi
  · rintro ⟨v,hv,hr⟩
    have hj : j < vs.length := by
      by_contra! he
      rw [List.getElem?_eq_none he] at hv
      contradiction
    have he : j/b*b + (Stream.lane hb j).val = j := Nat.div_add_mod' _ _
    refine ⟨j/b,Stream.packet hb hj,Stream.lane hb j,by rw [Nat.zero_add,he],?_⟩
    rw [show a+1+2*(j/b)=a+2*(j/b)+1 by omega]
    exact (h.front _ (Stream.packet hb hj) _).mpr ⟨v,by unfold slot;rw [he];exact hv,hr⟩

end WMI.GX.Bits.Front.Emit
