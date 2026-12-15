import WMI.SearchFilterStage

/-!
# From lane records to actual target calls

Each sorted column has a physical stripe/lane pair. There can be
arbitrary holes and padding. Only occupied lanes must be valid. A
row is consumed by enumeration, not by scanning its target universe.
-/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}

def positions (L j : ℕ) : Parts → List ℕ
  | [] => []
  | js::rs => js.map (fun i => j*L+i) ++ positions L (j+1) rs

def Lane (rs : Parts) (j i : ℕ) := i ∈ (rs[j]?).getD []

theorem pos_mem {m : ℕ} : m ∈ positions L j rs ↔
    ∃ h i, Lane rs h i ∧ m = (j+h)*L+i := by
  induction rs generalizing j with
  | nil =>
    simp [positions,Lane]
  | cons js rs ih =>
    rw [positions,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨i,hi,rfl⟩|⟨h,i,hi,rfl⟩)
      · exact ⟨0,i,hi,rfl⟩
      · exact ⟨h+1,i,hi,by rw [show j+1+h=j+(h+1) by omega]⟩
    · rintro ⟨_|h,i,hi,rfl⟩
      · exact .inl ⟨i,hi,rfl⟩
      · exact .inr ⟨h,i,hi,by rw [show j+(h+1)=j+1+h by omega]⟩

theorem pos_length : (positions L j rs).length = bits rs := by
  induction rs generalizing j with
  | nil => rfl
  | cons js rs ih => rw [positions,List.length_append,List.length_map,ih,bits_cons]

theorem pos_increasing (ordered : ∀ js ∈ rs, js.Pairwise (· < ·))
    (small : ∀ h i, Lane rs h i → i < L) :
    (positions L j rs).Pairwise (· < ·) := by
  induction rs generalizing j with
  | nil => simp [positions]
  | cons js rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ordered
    rw [positions,List.pairwise_append,List.pairwise_map]
    refine ⟨head.imp (by intros;omega),ih tail (fun h i hi => small (h+1) i hi),?_⟩
    intro m hm w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨h,e,_,rfl⟩ := pos_mem.mp hw
    have := small 0 i hi
    have t := Nat.mul_le_mul_right L (Nat.le_add_right (j+1) h)
    rw [Nat.succ_mul] at t
    omega

structure Slots (b : ℕ) where
  L : ℕ
  k : ℕ
  cols : Seen
  chunk : Node → ℕ
  lane : Node → Fin b
  node : ℕ → Node
  limit : ∀ x ∈ cols, chunk x < k
  bounded : ∀ x ∈ cols, (lane x).val < L
  ordered : cols.Pairwise (fun x y => chunk x*L+(lane x).val < chunk y*L+(lane y).val)
  inverse : ∀ x ∈ cols, node (chunk x*L+(lane x).val) = x

def Slots.key (C : Slots b) (x : Node) := C.chunk x*C.L+(C.lane x).val

def Slots.Clean (C : Slots b) (rs : Parts) :=
  (∀ js ∈ rs, js.Pairwise (· < ·)) ∧
    ∀ h i, Lane rs h i → ∃ x ∈ C.cols, C.chunk x = h ∧ (C.lane x).val = i

def Slots.targets (C : Slots b) (rs : Parts) :=
  C.cols.filter fun x => read rs (C.chunk x) (C.lane x).val

theorem Slots.positions_eq {C : Slots b} (clean : C.Clean rs) :
    positions C.L 0 rs = (C.targets rs).map C.key := by
  have small (h i) (hi : Lane rs h i) : i < C.L := by
    obtain ⟨x,hx,_,rfl⟩ := clean.2 _ _ hi
    exact C.bounded x hx
  refine List.Pairwise.eq_of_mem_iff (pos_increasing clean.1 small)
    (List.pairwise_map.mpr (C.ordered.filter _)) ?_
  intro m
  rw [pos_mem,List.mem_map]
  constructor
  · rintro ⟨h,i,hi,rfl⟩
    obtain ⟨x,hx,rfl,rfl⟩ := clean.2 _ _ hi
    exact ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true hi⟩,by simp [key]⟩
  · rintro ⟨x,hx,rfl⟩
    have bit := (List.mem_filter.mp hx).2
    unfold Cross.read at bit
    have h := of_decide_eq_true bit
    exact ⟨C.chunk x,(C.lane x).val,h,by simp [key]⟩

theorem Slots.unpack {C : Slots b} (clean : C.Clean rs) :
    (positions C.L 0 rs).map C.node = C.targets rs := by
  rw [positions_eq clean,List.map_map]
  symm
  apply (List.map_id (C.targets rs)).symm.trans
  symm
  refine List.map_congr_left ?_
  intro x hx
  exact C.inverse x ((List.mem_filter.mp hx).1)

def assemble (C : Slots b) : Parts → List Packet → List Token
  | _,[] => []
  | rs,.frame e::xs => .keep e :: assemble C rs xs
  | rs,.seed v::xs => .plain v :: assemble C rs xs
  | rs,.row _::xs =>
      ((positions C.L 0 (rs.take C.k)).map (fun m => Token.cross (C.node m))) ++
        assemble C (rs.drop C.k) xs

def Aligned (C : Slots b) : Parts → List Packet → Prop
  | rs,[] => rs=[]
  | rs,.frame _::xs | rs,.seed _::xs => Aligned C rs xs
  | rs,.row _::xs => C.k ≤ rs.length ∧ C.Clean (rs.take C.k) ∧ Aligned C (rs.drop C.k) xs

theorem aligned {C : Slots b} {xs : List Packet} (h : Aligned C rs xs) :
    assemble C rs xs = interpret C.chunk C.lane C.cols C.k rs xs := by
  induction xs generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | frame | seed => simp only [assemble,interpret,ih h]
    | row v =>
      rw [assemble,interpret,ih h.2.2]
      have e := congrArg (List.map Token.cross) (Slots.unpack h.2.1)
      rw [List.map_map] at e
      exact congrArg (· ++ _) e

end WMI.Search.Splice
