import WMI.SearchRoute
import WMI.GXProgress

/-!
# The accepted DFS stack is a path in the actual dictionary network

Given a successful capped search, decode *that run's* unreturned frames
to the original labels.  All edges are zero-length dictionary arcs and
all targets are visible through the epoch mask.  The two endpoint
singletons are present in their respective bases.
-/
namespace WMI.GX.Net.Priority

open WMI.Search WMI.Search.Cut
variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}

def nodeKey : Node → Bool × ℕ
  | .source i n | .target i n => (i,n)

variable [DecidableEq E]

theorem key_node (p : Priority E r) (s : c.At) (v : V E r) :
    nodeKey (p.node s v) = (v.1,p.tag v.2) := by
  rcases v with ⟨i,e|j⟩
  · cases i <;> by_cases h : matched s e <;> simp [node,nodeKey,h]
  · cases i <;> rfl

theorem node_inj (p : Priority E r) (s : c.At) : Function.Injective (p.node s) := by
  intro u v h
  have e := congrArg nodeKey h
  rw [key_node, key_node] at e
  exact Prod.ext (Prod.mk.inj e).1 (p.inj (Prod.mk.inj e).2)

omit [DecidableEq E] in
theorem seed_shape {f : Frozen} {n : ℕ} {v : Stack.Vertex}
    (hs : (n,v) ∈ p.seeds s f) :
    ∃ i j : Fin r, s.b₀ i = .inr j ∧ n = i.val ∧
      v = f.part (.source false (p.tag (.inr j))) := by
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp hs
  cases hj : s.b₀ i with
  | inl => simp [hj] at he
  | inr j =>
    simp [hj] at he
    exact ⟨i,j,hj,he.1.symm,he.2.symm⟩

omit [DecidableEq E] in
theorem forgot (f : Frozen) (v : Node) : Stack.forget (f.part v) = v := by
  unfold Frozen.part
  split <;> rfl

omit [DecidableEq E] in
theorem leftRoots (p : Priority E r) (s : c.At) (f : Frozen) :
    Stack.LeftRoots (p.seeds s f) := by
  intro n v hv
  obtain ⟨i,j,_,_,rfl⟩ := seed_shape hv
  exact ⟨_,forgot _ _⟩

omit [DecidableEq E] in
theorem correctRegion (p : Priority E r) (s : c.At) (f : Frozen)
    (n : ℕ) (v : Stack.Vertex) (hv : (n,v) ∈ p.seeds s f) : f.CorrectRegion v := by
  obtain ⟨i,j,_,_,rfl⟩ := seed_shape hv
  unfold Frozen.part
  split
  · trivial
  · exact Nat.lt_of_not_ge (by assumption)

inductive TightRoute (p : Priority E r) (s : c.At) (x y : Labels E r)
    (mask : Bool → ℕ → Bool) : List (V E r) → Prop
  | root (i j : Fin r) (he : s.b₀ i = .inr j) :
      TightRoute p s x y mask [(false,.inr j)]
  | step {a : Dist.Edge (V E r)} {rest : List (V E r)}
      (prev : TightRoute p s x y mask (a.src :: rest))
      (arc : Arc s x y a) (zero : a.len = 0) (vis : allowed mask (p.node s a.dst)) :
      TightRoute p s x y mask (a.dst :: a.src :: rest)

variable [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y) (hl : ∀ e, e ∈ labels)
    (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem recover {stack : Seen}
    (path : let f := freeze hp ht hl mask cut; f.Trail (p.seeds s f) stack) :
    ∃ vs, TightRoute p s x y mask vs ∧ vs.map (p.node s) = stack := by
  induction path with
  | root serial v h =>
    obtain ⟨i,j,he,_,rfl⟩ := seed_shape h
    exact ⟨_,.root i j he,by rw [forgot]; rfl⟩
  | @step u v rest prev arc ih =>
    obtain ⟨vs,hr,hmap⟩ := ih
    obtain ⟨a,ha,hz,hu,hv⟩ := (adj_iff hp ht hl mask cut).mp arc.1
    cases vs with
    | nil => cases hmap
    | cons z zs =>
      obtain ⟨he,hrest⟩ := List.cons.inj hmap
      have eq := p.node_inj s (he.trans hu.symm)
      subst z
      have vis : allowed mask (p.node s a.dst) := by
        rw [hv]
        cases v <;> exact arc.2
      refine ⟨_,.step hr ha hz vis,?_⟩
      rw [List.map_cons, List.map_cons, hv, hu, hrest]


theorem terminal_label {v : V E r} {t : ℕ} (he : p.node s v = .target true t)
    (hm : (freeze hp ht hl mask cut).mate true t = false) :
    ∃ k : Fin r, v = (true,.inr k) := by
  have ht' := congrArg nodeKey he
  rw [key_node] at ht'
  rcases v with ⟨i,e|j⟩
  · have hi : i = true := (Prod.mk.inj ht').1
    have hl' : p.tag (.inl e) = t := (Prod.mk.inj ht').2
    subst i t
    by_cases h : matched s e
    · have hb : (freeze hp ht hl mask cut).mate true (p.tag (.inl e)) = true :=
        (adj_iff hp ht hl mask cut).mpr ⟨_,.back e h,rfl,
          by simp [Net.back,node,h], by simp [Net.back,node,h]⟩
      rw [hm] at hb
      contradiction
    · simp [node,h] at he
  · have hi : i = true := (Prod.mk.inj ht').1
    exact ⟨j, by rw [hi]⟩

omit [DecidableEq K] in
theorem TightRoute.right_mem {mask : Bool → ℕ → Bool} {vs : List (V E r)}
    (path : TightRoute p s x y mask vs) {k : Fin r}
    (eq : vs.head? = some (true,.inr k)) : ∃ i, s.b₁ i = .inr k := by
  cases path with
  | root => simp at eq
  | step _ ha _ _ =>
    cases ha with
    | back => simp [Net.back] at eq
    | forward => simp [Net.forward] at eq
    | left => simp [Net.left] at eq
    | right e i _ _ => exact ⟨i,by simpa [Net.right] using eq⟩

theorem recovered {stack : Seen}
    (path : let f := freeze hp ht hl mask cut; Stack.Won f.dag (p.seeds s f) stack) :
    stack.Nodup ∧ ∃ i k : Fin r, s.b₁ i = .inr k ∧ ∃ vs,
      TightRoute p s x y mask ((true,.inr k) :: vs) ∧
      ((true,.inr k) :: vs).map (p.node s) = stack := by
  obtain ⟨hf,hnd,t,hh,hm⟩ := Frozen.successful (p.correctRegion s _) path
  obtain ⟨vs,hr,he⟩ := recover hp ht hl mask cut hf
  subst stack
  cases vs with
  | nil => contradiction
  | cons v vs =>
    obtain ⟨k,hv⟩ := terminal_label hp ht hl mask cut (Option.some.inj hh) hm
    subst v
    obtain ⟨i,hi⟩ := hr.right_mem rfl
    exact ⟨hnd,i,k,hi,vs,hr,rfl⟩

theorem doubling_route {cap : ℕ} {events : List Event}
    (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))
    (hit : ∃ e ∈ events, cost e = .win) :
    ∃ ps, Stack.exchanges events = some ps ∧ ps ≠ [] ∧ ps.length % 2 = 0 ∧
      Stack.Alternating ps.reverse false ∧ (Stack.back ps.reverse).Nodup ∧
      ∃ i k : Fin r, s.b₁ i = .inr k ∧ ∃ vs,
      TightRoute p s x y mask ((true,.inr k) :: vs) ∧
      ((true,.inr k) :: vs).map (p.node s) = Stack.back ps.reverse := by
  obtain ⟨ps,hps,ne,even,alt,hw⟩ := Stack.doubling_exchanges hr
    (p.leftRoots s _) (inventory_bounds hp ht hl mask cut false)
    (inventory_bounds hp ht hl mask cut true) result hit
  exact ⟨ps,hps,ne,even,alt,recovered hp ht hl mask cut hw⟩

end WMI.GX.Net.Priority
