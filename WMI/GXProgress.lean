import WMI.GXSupply

/-!
# A deficient exhausted Step forces success of the next frozen search

This is a composition of the actual finite-distance sweeps, clipped price
and priority update (with tie-preserving compression), the concrete frozen
DAG and the clipped doubling algorithm. It is a correctness theorem at the
matching-boundary level. No success, admissible path, lookup complexity,
terminal ordering or search-budget inequality is supplied by the caller.
-/

namespace WMI.GX.Net

open WMI.Search
open Dist

variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {Δ : ℕ} {labels : List E} {d : V E r → ℕ}

theorem matched_right {e : E} {i : Fin r} (he : s.b₁ i = .inl e) : matched s e := by
  have h := s.aligned (s.ρ.symm i)
  rw [Equiv.apply_symm_apply, he] at h
  refine ⟨s.ρ.symm i,?_⟩
  generalize s.b₀ (s.ρ.symm i) = z at h ⊢
  cases h
  rfl

variable [DecidableEq E] [DecidableEq K]

theorem free_distance (hl : ∀ e, e ∈ labels) (h : Minimum (initial s) (edges s x y labels) d)
    {e : E} (hm : ¬ matched s e) : d (false,.inl e) ≤ d (true,.inl e) := by
  have hx : ∀ f ∈ edges s x y labels, f.dst = (forward c x y e).dst → f = forward c x y e := by
    intro f hf
    rw [mem_edges hl] at hf
    cases hf with
    | forward a _ =>
      intro he
      simp only [forward, Prod.mk.injEq, Sum.inl.injEq, true_and] at he
      subst a; rfl
    | right a i _ _ =>
      intro he
      simp only [right, forward, Prod.mk.injEq, true_and] at he
      exact False.elim (hm (matched_right he))
    | back => simp [back,forward]
    | left => simp [left,forward]
  have hu := h.unique_in _ ((mem_edges hl _).mpr (.forward e hm)) hx
  have ht := h.le_init (false,.inl e)
  simp only [forward,initial] at hu ht
  exact le_trans (le_min ht (Nat.le_add_right _ _)) (le_of_eq hu.symm)

namespace Priority

section Keys
omit [DecidableEq K] [DecidableEq E]

def allTags (_p : Priority E r) (labels : List E) : List (E ⊕ Fin r) :=
  labels.map Sum.inl ++ (List.finRange r).map Sum.inr

def lookup (p : Priority E r) (labels : List E) (k : ℕ) : Option (E ⊕ Fin r) :=
  (p.allTags labels).find? (fun v => p.tag v == k)

theorem all_mem (p : Priority E r) (hl : ∀ e, e ∈ labels) (v : E ⊕ Fin r) :
    v ∈ p.allTags labels := by
  cases v <;> simp [allTags,hl]

theorem lookup_tag (p : Priority E r) (hl : ∀ e, e ∈ labels) (v : E ⊕ Fin r) :
    p.lookup labels (p.tag v) = some v := by
  unfold lookup
  cases h : (p.allTags labels).find? (fun z => p.tag z == p.tag v) with
  | none =>
    have hn := List.find?_eq_none.mp h v (p.all_mem hl v)
    simp at hn
  | some u =>
    have he := List.find?_some h
    exact congrArg some (p.inj (eq_of_beq he))

def update (p : Priority E r) (labels : List E) (d : V E r → ℕ) (top D : ℕ)
    (i : Bool) (k : ℕ) : ℕ :=
  let a := ((p.lookup labels k).map (fun z => d (i,z))).getD D
  priorityKey top (D - a) (p.t i k)

def keys (p : Priority E r) (labels : List E) (d : V E r → ℕ) (top D : ℕ) :=
  (p.allTags labels).flatMap (fun z =>
    [p.update labels d top D false (p.tag z),p.update labels d top D true (p.tag z)])

def next (p : Priority E r) (labels : List E) (d : V E r → ℕ) (top D : ℕ) :
    Priority E r where
  tag := p.tag
  inj := p.inj
  t := fun i k => compress (p.keys labels d top D) (p.update labels d top D i k)

theorem update_tag (p : Priority E r) (hl : ∀ e, e ∈ labels) (d : V E r → ℕ) (top D : ℕ)
    (i : Bool) (z : E ⊕ Fin r) :
    p.update labels d top D i (p.tag z) = priorityKey top (D - d (i,z)) (p.t i (p.tag z)) := by
  simp [update,p.lookup_tag hl]

theorem key_mem (p : Priority E r) (hl : ∀ e, e ∈ labels) (d : V E r → ℕ) (top D : ℕ)
    (i : Bool) (z : E ⊕ Fin r) :
    p.update labels d top D i (p.tag z) ∈ p.keys labels d top D := by
  exact List.mem_flatMap.mpr ⟨z,p.all_mem hl z,by cases i <;> simp⟩

theorem compressed_top (p : Priority E r) (hl : ∀ e, e ∈ labels) (d : V E r → ℕ) (top D : ℕ)
    (i : Bool) (z : E ⊕ Fin r) :
    (p.next labels d top D).t i (p.tag z) < 2 * (labels.length + r) := by
  have hm := compress_lt_length (p.key_mem hl d top D i z)
  have hs : (p.keys labels d top D).length = 2 * (labels.length + r) := by
    have hh (zs : List (E ⊕ Fin r)) : (zs.flatMap (fun z =>
      [p.update labels d top D false (p.tag z),p.update labels d top D true (p.tag z)])).length =
      2 * zs.length := by
      induction zs with
      | nil => rfl
      | cons z zs ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [keys,hh]
    simp [allTags]
  rw [hs] at hm
  exact hm

end Keys

variable {p : Priority E r} {top : ℕ}

theorem next_valid (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (hbound : ∀ i z, p.t i (p.tag z) ≤ top)
    (h : Minimum (initial s) (edges s x y labels) d) (D : ℕ) :
    (p.next labels d top D).Valid s (lowerPrice x (fun z => d (false,z)) D)
      (raisePrice y (fun z => d (true,z)) D) := by
  have hb := graph_bellman hp hl h
  constructor
  · intro i e hm hn he
    let a := s.b₀ i
    let b : E ⊕ Fin r := .inl e
    let u : Key := ⟨x a,p.t false (p.tag a),false⟩
    let v : Key := ⟨x b,p.t false (p.tag b),false⟩
    have hu : Ordered u v := ⟨hp.left i e hn,fun h' => ⟨ht.left i e hm hn h',id⟩⟩
    have hh := hu.hungarian (ds := d (false,a)) (df := d (false,b))
      (hbound false a) (hbound false b) (hb.left i e hn) D
    simp only [Priority.next]
    apply compress_mono
    rw [p.update_tag hl,p.update_tag hl]
    exact (hh.2 he).1
  · intro i e hm hn he
    let a := s.b₁ i
    let b : E ⊕ Fin r := .inl e
    let u : Key := ⟨-y b,p.t true (p.tag b),false⟩
    let v : Key := ⟨-y a,p.t true (p.tag a),false⟩
    have hu : Ordered u v :=
      ⟨neg_le_neg (hp.right i e hn),fun h' => ⟨ht.right i e hm hn (neg_inj.mp h').symm,id⟩⟩
    have htri : (d (true,a) : ℤ) ≤ d (true,b) + (u.p - v.p) := by
      have := hb.right i e hn
      simp only [u,v,a,b]
      omega
    have hh := hu.hungarian (ds := d (true,b)) (df := d (true,a))
      (hbound true b) (hbound true a) htri D
    simp only [Priority.next]
    apply compress_mono
    rw [p.update_tag hl,p.update_tag hl]
    apply (hh.2 _).1
    simp only [liftBy,u,v,a,b]
    simp only [raisePrice] at he
    omega
  · intro e hm
    simp only [Priority.next]
    apply compress_strict (p.key_mem hl _ _ _ _ _)
    rw [p.update_tag hl,p.update_tag hl,agree hl h hm]
    exact Nat.add_lt_add_right (ht.paired e hm) _
  · intro e hm
    simp only [Priority.next]
    apply compress_strict (p.key_mem hl _ _ _ _ _)
    rw [p.update_tag hl,p.update_tag hl, priorityKey_lt_iff (hbound _ _) (hbound _ _)]
    have := free_distance hl h hm
    have := ht.free e hm
    omega

variable [Fintype E]

theorem next_success (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (hbound : ∀ i z, p.t i (p.tag z) ≤ top)
    (hd : 0 < s.deficit)
    (hex : ∀ i j e, s.b₀ i = .inr j → s.A₀ i (.inl e) ≠ 0 → x (.inl e) < x (.inr j))
    (cut : ℕ) :
    let dist := Dist.run (edges s x y labels) (initial s) (Fintype.card (V E r))
    ∃ D : ℕ, 0 < D ∧ D < 5*r+1 ∧
      (∃ i k, s.b₁ i = .inr k ∧ dist (true,.inr k) = D) ∧
      (∀ i k, s.b₁ i = .inr k → D ≤ dist (true,.inr k)) ∧
      ∃ hp' : Prices c s (lowerPrice x (fun z => dist (false,z)) D)
        (raisePrice y (fun z => dist (true,z)) D) (Δ+D),
      ∃ ht' : (p.next labels dist top D).Valid s
        (lowerPrice x (fun z => dist (false,z)) D) (raisePrice y (fun z => dist (true,z)) D),
      let f := freeze hp' ht' hl (fun _ _ => false) cut
      ∃ cap events, doubling r labels.length f.dag ((p.next labels dist top D).seeds s f) [] [] =
        some (cap,events) ∧ ∃ e ∈ events, cost e = .win := by
  obtain ⟨D,hD,hmax,⟨i,k,hi,hk,_,hr⟩,hmin,hp'⟩ := Net.search hp hl hd hex
  have ht' := next_valid hp ht hl hbound (enough _ _ _ le_rfl) D
  exact ⟨D,hD,hmax,⟨i,k,hi,hk⟩,hmin,hp',ht',fresh_success hp' ht' hl cut (Nat.zero_lt_of_lt k.isLt) hr⟩

end Priority
end WMI.GX.Net

