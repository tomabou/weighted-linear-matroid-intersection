import WMI.PackedEmit

/-!
# Equal-length arithmetic streams over packed vectors

All gate addresses are generated on the RAM, not passed as a tape.
A zero input stride means broadcasting one wire. The output addresses
must be distinct and disjoint from both input ranges. The two inputs may
overlap or coincide. This permits coefficient multiplication of whole
suffix blocks, accumulation and leaf pointwise products.
-/

namespace WMI.Packed.Affine
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit
variable {F : Type} {b m n : ℕ}

structure Batch (m n : ℕ) where
  op : Bool
  p : Triple
  d : Triple
  l : Fin n → Fin m
  r : Fin n → Fin m
  out : Fin n → Fin m
  left : ∀ i, (l i).val = p.x + i.val*d.x
  right : ∀ i, (r i).val = p.y + i.val*d.y
  dest : ∀ i, (out i).val = p.z + i.val*d.z
  inj : Function.Injective out
  sepL : ∀ i j, l i ≠ out j
  sepR : ∀ i j, r i ≠ out j

variable (B : Batch m n)

def gate (i : Fin n) : Gate m := ⟨B.op,B.l i,B.r i,B.out i,B.sepL i i,B.sepR i i⟩

def trace : List (Gate m) := (List.finRange n).map (gate B)

@[simp] theorem trace_length : (trace B).length = n := by simp [trace]

private theorem pattern_suffix (xs : List (Fin n)) (a : ℕ)
    (h : ∀ (j : ℕ) (hj : j < xs.length), (xs[j]).val = a+j) :
    Pattern B.op B.d
      ⟨B.p.x+a*B.d.x,B.p.y+a*B.d.y,B.p.z+a*B.d.z⟩ (xs.map (gate B)) := by
  induction xs generalizing a with
  | nil => trivial
  | cons i xs ih =>
    have he : i.val = a := h 0 (by simp)
    rw [List.map_cons,Pattern]
    refine ⟨rfl,?_,?_,?_,?_⟩
    · simpa [gate,he] using B.left i
    · simpa [gate,he] using B.right i
    · simpa [gate,he] using B.dest i
    · have hh := ih (a+1) (by
        intro j hj
        rw [show a+1+j=a+(j+1) by omega]
        exact h (j+1) (by simp; omega))
      simp only [Triple.step,Nat.succ_mul,Nat.add_assoc] at hh ⊢
      exact hh

theorem pattern : Pattern B.op B.d B.p (trace B) := by
  simpa [trace] using pattern_suffix B (List.finRange n) 0 (by intros; simp)

def op (add mul : F → F → F) := if B.op then mul else add

variable (add mul : F → F → F)

private theorem eval_list (xs : List (Fin n)) (v : Values F m)
    (x y : Fin n → F) (hx : ∀ i, v (B.l i) = some (x i))
    (hy : ∀ i, v (B.r i) = some (y i)) :
    let t := eval add mul (xs.map (gate B)) v
    (∀ j ∈ xs, t (B.out j) = some (op B add mul (x j) (y j))) ∧
      ∀ z, (∀ i ∈ xs, z ≠ B.out i) → t z = v z := by
  induction xs generalizing v with
  | nil => exact ⟨fun _ he => False.elim (List.not_mem_nil he),fun _ _ => rfl⟩
  | cons i xs ih =>
    let u := (gate B i).step add mul v
    have hl : ∀ j, u (B.l j) = some (x j) := by
      intro j
      simp [u, Gate.step, gate, B.sepL j i, hx]
    have hr : ∀ j, u (B.r j) = some (y j) := by
      intro j
      simp [u, Gate.step, gate, B.sepR j i, hy]
    obtain ⟨ht,hf⟩ := ih u hl hr
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases h : j ∈ xs
      · exact ht j h
      have he := (List.mem_cons.mp hj).resolve_right h
      subst j
      have hh : ∀ z ∈ xs, B.out i ≠ B.out z :=
        fun z hz h' => h ((B.inj h').symm ▸ hz)
      exact (hf _ hh).trans (by simp [u,gate,Gate.step,Gate.op,op,hx,hy])
    · intro z hz
      have he := hz i (List.mem_cons_self)
      exact (hf z (fun j hj => hz j (List.mem_cons_of_mem _ hj))).trans
        (by simp [u,Gate.step,gate,he])

theorem eval_trace (v : Values F m)
    (x y : Fin n → F) (hx : ∀ i, v (B.l i) = some (x i))
    (hy : ∀ i, v (B.r i) = some (y i)) (i : Fin n) :
    eval add mul (trace B) v (B.out i) = some (op B add mul (x i) (y i)) :=
  (eval_list B add mul (List.finRange n) v x y hx hy).1 i (List.mem_finRange i)

/-- There is a semantic view containing every currently valid wire,
with no hypothesis on the unused part of RAM. -/
private theorem observe (c : Codec F) (s : State b) (lane : Fin b) :
    ∃ v : Values F m, Represents c s lane v ∧
      ∀ z : Fin m, ∀ x, Enc c s (base c b z) lane x → v z = some x := by
  classical
  let v : Values F m := fun z =>
    if h : ∃ x, Enc c s (base c b z) lane x then some h.choose else none
  refine ⟨v,?_,?_⟩
  · intro z x hx
    unfold v at hx
    split at hx
    · rename_i h
      rw [← Option.some.inj hx]
      exact h.choose_spec
    · contradiction
  · intro z x hx
    have h : ∃ u, Enc c s (base c b z) lane u := ⟨x,hx⟩
    rw [show v z = _ from dite_eq_left h]
    exact congrArg some ((hx _).mp ((h.choose_spec _).mpr rfl))

/-- At most 6 + n·(32+4q+12q²) scalar instructions, including the
producer and consumer of the tape. The only stored initial data needed
are the active inputs; the scratch, result and tape may be dirty. -/
theorem generate (c : Codec F) {pc : ℕ} {s : State b}
    (h : Prep s pc B.op B.p B.d n)
    (hl : Layout c m b) (lo : m*c.symbols.length ≤ pc)
    (fit : pc+4*n ≤ 2^b) (span : (launch c add mul).span < 2^b) :
    ∃ t steps, RAM.run (compile (launch c add mul)) steps (word b 0) s = some t ∧
      steps ≤ 6+n*(32+cost c) ∧
      ∀ (lane : Fin b) (x y : Fin n → F),
        (∀ i, Enc c s (base c b (B.l i)) lane (x i)) →
        (∀ i, Enc c s (base c b (B.r i)) lane (y i)) →
        ∀ i, Enc c t (base c b (B.out i)) lane (op B add mul (x i) (y i)) := by
  obtain ⟨t,steps,he,ht,_,hv⟩ := generate_run c add mul (pattern B)
    (by rw [trace_length]; exact h) hl lo (by rw [trace_length]; exact fit) span
  rw [trace_length] at ht
  refine ⟨t,steps,he,ht,?_⟩
  intro lane x y hx hy i
  obtain ⟨v,hρ,hv'⟩ := observe (m := m) c s lane
  exact hv lane v hρ _ _ (eval_trace B add mul v x y
    (fun j => hv' _ _ (hx j)) (fun j => hv' _ _ (hy j)) i)

/-- The elementary packing used in a fixed linear form: wire 0 broadcasts
a coefficient to n neighbouring wires, writing the following n positions. -/
def scale (n : ℕ) : Batch (1+n+n) n where
  op := true
  p := ⟨0,1,1+n⟩
  d := ⟨0,1,1⟩
  l := fun _ => ⟨0,by omega⟩
  r := fun i => ⟨1+i.val,by omega⟩
  out := fun i => ⟨1+n+i.val,by omega⟩
  left := fun _ => by simp
  right := fun _ => by simp
  dest := fun _ => by simp
  inj := by intro i j he; simp at he; omega
  sepL := by intros; simp
  sepR := by intros; simp; omega

/-- Two n-wire operands, plus n fresh wires. In particular this covers
the leaf products and the accumulation of equal-sized suffix blocks. -/
def pair (mul : Bool) (n : ℕ) : Batch (n+n+n) n where
  op := mul
  p := ⟨0,n,n+n⟩
  d := ⟨1,1,1⟩
  l := fun i => ⟨i.val,by omega⟩
  r := fun i => ⟨n+i.val,by omega⟩
  out := fun i => ⟨n+n+i.val,by omega⟩
  left := fun _ => by simp
  right := fun _ => by simp
  dest := fun _ => by simp
  inj := by intro i j he; simp at he; omega
  sepL := by intros; simp; omega
  sepR := by intros; simp; omega

end WMI.Packed.Affine
