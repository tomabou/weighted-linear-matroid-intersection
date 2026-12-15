import WMI.SearchNetwork
import WMI.GXMatching
import WMI.CostTrace

/-!
# Turning the actual accepted stack into paired pivots

Read a reversed network stack forward, in four-vertex chunks. Each chunk
is an unmatched entering pair and its two nonzero exchange entries, followed
by either the terminal singleton or a matched pair. The remaining suffix has
the same slot labels in the original and partially updated bases. Thus
the dynamic augmentation chain and the price trace use the very same
entering and leaving sequences.
-/
namespace WMI.GX.Net.Priority
open Augment WMI.Search
variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {mask : Bool → ℕ → Bool} {k : Fin r}
variable {u v : V E r} {vs : List (V E r)}

inductive Walk (s : c.At) (x y : Labels E r) (k : Fin r) :
    V E r → List (V E r) → Prop
  | stop : Walk s x y k (true,.inr k) []
  | cons {a : Dist.Edge (V E r)} {vs : List (V E r)}
      (arc : Arc s x y a) (zero : a.len = 0) (tail : Walk s x y k a.dst vs) :
      Walk s x y k a.src (a.dst :: vs)

theorem Walk.peel (h : Walk s x y k u vs) (hu : u ≠ (true,.inr k)) :
    ∃ a rest, Arc s x y a ∧ a.len = 0 ∧ a.src = u ∧ vs = a.dst :: rest ∧
      Walk s x y k a.dst rest := by
  cases h with
  | stop => contradiction
  | cons arc hz tail => exact ⟨_,_,arc,hz,rfl,rfl,tail⟩

theorem TightRoute.splice [DecidableEq E] {rest : List (V E r)}
    (h : TightRoute p s x y mask (u :: rest)) (tail : Walk s x y k u vs) :
    ∃ (i z : Fin r) (xs : List (V E r)), s.b₀ i = .inr z ∧
      Walk s x y k (false,s.b₀ i) xs ∧
      (false,s.b₀ i) :: xs = rest.reverse ++ u :: vs := by
  generalize hw : u :: rest = seq at h
  induction h generalizing u rest vs with
  | root i j he =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj hw
    exact ⟨i,j,vs,he,he.symm ▸ tail,by simp [he]⟩
  | @step a rem prev arc hz _ ih =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj hw
    obtain ⟨i,z,xs,hs,hh,ee⟩ := ih (.cons arc hz tail) rfl
    exact ⟨i,z,xs,hs,hh,by simpa using ee⟩

variable (hp : Prices c s x y Δ)
include hp

theorem Walk.depart {i : Fin r} (w : Walk s x y k (false,s.b₀ i) vs) :
    ∃ e rest, vs = (false,.inl e) :: rest ∧ ¬matched s e ∧ s.A₀ i (.inl e) ≠ 0 ∧
      x (s.b₀ i) = x (.inl e) ∧ Walk s x y k (false,.inl e) rest := by
  obtain ⟨a,rest,ha,hz,he,hvs,tail⟩ := w.peel (by simp)
  cases ha with
  | back => simp [Net.back] at he
  | right => simp [Net.right] at he
  | forward e hm =>
    simp [Net.forward] at he
    exact False.elim (hm ⟨i,he.symm⟩)
  | left e j hm hn =>
    simp [Net.left] at he
    have inj : Function.Injective s.b₀ :=
      CommonBasis.injective ⟨s.left.basis,s.left.basis⟩
    obtain rfl := inj he
    simp only [Net.left] at hz
    have := hp.left j e hn
    exact ⟨e,rest,hvs,hm,hn,by omega,tail⟩

theorem Walk.forward_free {e : E} (w : Walk s x y k (false,.inl e) vs) (hm : ¬matched s e) :
    ∃ rest, vs = (true,.inl e) :: rest ∧ x (.inl e) + y (.inl e) = c.w e - 1 ∧
      Walk s x y k (true,.inl e) rest := by
  obtain ⟨a,rest,ha,hz,he,hvs,tail⟩ := w.peel (by simp)
  cases ha with
  | back => simp [Net.back] at he
  | right => simp [Net.right] at he
  | left b j _ _ =>
    simp [Net.left] at he
    exact False.elim (hm ⟨j,he⟩)
  | forward b _ =>
    simp [Net.forward] at he
    subst b
    simp only [Net.forward] at hz
    have := hp.lower e
    exact ⟨rest,hvs,by omega,tail⟩

theorem Walk.arrive {e : E} (w : Walk s x y k (true,.inl e) vs) (hm : ¬matched s e) :
    ∃ j rest, vs = (true,s.b₁ j) :: rest ∧ s.A₁ j (.inl e) ≠ 0 ∧
      y (.inl e) = y (s.b₁ j) ∧ Walk s x y k (true,s.b₁ j) rest := by
  obtain ⟨a,rest,ha,hz,he,hvs,tail⟩ := w.peel (by simp)
  cases ha with
  | left => simp [Net.left] at he
  | forward => simp [Net.forward] at he
  | back b hb =>
    simp [Net.back] at he
    subst b
    contradiction
  | right b j _ hn =>
    simp [Net.right] at he
    subst b
    simp only [Net.right] at hz
    have := hp.right j e hn
    exact ⟨j,rest,hvs,hn,by omega,tail⟩

omit hp in
theorem Walk.back_matched {b : E} (w : Walk s x y k (true,.inl b) vs) (hm : matched s b) :
    ∃ rest, vs = (false,.inl b) :: rest ∧ Walk s x y k (false,.inl b) rest := by
  obtain ⟨a,rest,ha,hz,he,hvs,tail⟩ := w.peel (by simp)
  cases ha with
  | left => simp [Net.left] at he
  | forward => simp [Net.forward] at he
  | right e _ hf _ =>
    simp [Net.right] at he
    subst e
    contradiction
  | back e _ =>
    simp [Net.back] at he
    subst e
    exact ⟨rest,hvs,tail⟩

omit hp in
theorem Walk.stops {j : Fin r} (w : Walk s x y k (true,.inr j) vs) : j = k ∧ vs = [] := by
  generalize hv : ((true,.inr j) : V E r) = u at w
  cases w with
  | stop => simp at hv; exact ⟨hv,rfl⟩
  | cons ha _ _ =>
    cases ha <;> simp [Net.left,Net.right,Net.forward,Net.back] at hv

omit hp

structure Chunk (s : c.At) (x y : Labels E r) (i j : Fin r) (a : E) : Prop where
  free : ¬matched s a
  left : s.A₀ i (.inl a) ≠ 0
  right : s.A₁ j (.inl a) ≠ 0
  hx : x (s.b₀ i) = x (.inl a)
  hy : y (.inl a) = y (s.b₁ j)
  ha : x (.inl a) + y (.inl a) = c.w a - 1

inductive Segments (s : c.At) (x y : Labels E r) (k : Fin r) :
    Fin r → List (V E r) → List E → List E → Prop
  | done {i j : Fin r} {a : E} (h : Chunk s x y i j a) (last : s.b₁ j = .inr k) :
      Segments s x y k i
        [(false,.inl a), (true,.inl a), (true,s.b₁ j)] [a] []
  | more {i j l : Fin r} {a b : E} {vs : List (V E r)} {ins outs : List E}
      (h : Chunk s x y i j a) (right : s.b₁ j = .inl b) (next : s.b₀ l = .inl b)
      (tail : Segments s x y k l vs ins outs) :
      Segments s x y k i ((false,.inl a) :: (true,.inl a) :: (true,s.b₁ j) ::
        (false,s.b₀ l) :: vs) (a::ins) (b::outs)

include hp in
theorem Walk.segments {i : Fin r} (w : Walk s x y k (false,s.b₀ i) vs) :
    ∃ ins outs, Segments s x y k i vs ins outs := by
  generalize hn : vs.length = n
  induction n using Nat.strong_induction_on generalizing vs i with
  | h n ih =>
  obtain ⟨a,r₁,rfl,free,hl,hx,t₁⟩ := w.depart hp
  obtain ⟨r₂,rfl,ha,t₂⟩ := t₁.forward_free hp free
  obtain ⟨j,r₃,rfl,hr,hy,t₃⟩ := t₂.arrive hp free
  have chunk : Chunk s x y i j a := ⟨free,hl,hr,hx,hy,ha⟩
  cases hj : s.b₁ j with
  | inr z =>
    rw [hj] at t₃
    obtain ⟨rfl,rfl⟩ := t₃.stops
    rw [← hj]
    exact ⟨_,_,.done chunk hj⟩
  | inl b =>
    have hmatch := Net.matched_right hj
    obtain ⟨l,hl⟩ := hmatch
    rw [hj] at t₃
    obtain ⟨r₄,rfl,t₄⟩ := t₃.back_matched ⟨l,hl⟩
    rw [← hl] at t₄
    obtain ⟨ins,outs,hs⟩ := ih r₄.length (by simp at hn; omega) t₄ rfl
    exact ⟨a::ins,b::outs,by simpa only [hj,hl] using Segments.more chunk hj hl hs⟩


variable {i j l : Fin r} {ins outs : List E}

include hp in
theorem Segments.tight (seq : Segments s x y k i vs ins outs) :
    WMI.Cost.Trace.Tight c.w x y (s.b₀ i) (.inr k) ins outs := by
  induction seq with
  | done h ht => exact .terminal h.hx (ht ▸ h.hy) h.ha
  | more h hr hn _ ih =>
    rw [hn] at ih
    exact .through h.hx (hr ▸ h.hy) h.ha (hp.matched _ _ hn) ih

structure Remaining (s : c.At) (L R : Slots E r) (vs : List (V E r)) : Prop where
  left : ∀ z, (false,z) ∈ vs → ∀ u, L u = z ↔ s.b₀ u = z
  right : ∀ z, (true,z) ∈ vs → ∀ u, R u = z ↔ s.b₁ u = z

variable {L R : Slots E r} {a : E}

def four (s : c.At) (i j : Fin r) (a : E) (vs : List (V E r)) :=
  (false,s.b₀ i) :: (false,.inl a) :: (true,.inl a) :: (true,s.b₁ j) :: vs

theorem Remaining.after (h : Remaining s L R (four s i j a vs))
    (hn : (four s i j a vs).Nodup) :
    Remaining s (Function.update L i (.inl a)) (Function.update R j (.inl a)) vs := by
  obtain ⟨hs,hn⟩ := List.nodup_cons.mp hn
  obtain ⟨hl,hn⟩ := List.nodup_cons.mp hn
  obtain ⟨hr,hn⟩ := List.nodup_cons.mp hn
  have ht := (List.nodup_cons.mp hn).1
  constructor
  · intro z hz u
    by_cases he : u = i
    · subst u
      rw [Function.update_self]
      constructor
      · intro e; subst z; exact False.elim (hl (by simp [hz]))
      · intro e; subst z; exact False.elim (hs (by simp [hz]))
    · rw [Function.update_of_ne he]
      exact h.left z (by simp [four,hz]) u
  · intro z hz u
    by_cases he : u = j
    · subst u
      rw [Function.update_self]
      constructor
      · intro e; subst z; exact False.elim (hr (by simp [hz]))
      · intro e; subst z; exact False.elim (ht hz)
    · rw [Function.update_of_ne he]
      exact h.right z (by simp [four,hz]) u

theorem Segments.replay (seq : Segments s x y k i vs ins outs)
    (h : Remaining s L R ((false,s.b₀ i) :: vs)) (hn : ((false,s.b₀ i) :: vs).Nodup) :
    ∃ L' R', Augment.Chain L R i L' R' ins outs := by
  induction seq generalizing L R with
  | @done i j a chunk ht =>
    have hz : R j = .inr k := (h.right _ (by simp [ht]) j).mpr ht
    exact ⟨_,_,.close hz⟩
  | @more i j l a b vs ins outs chunk hr hl _ ih =>
    have hf : ∀ u, L u ≠ .inl a := fun u eq =>
      chunk.free ⟨u,(h.left _ (by simp) u).mp eq⟩
    have hz : R j = .inl b := (h.right _ (by simp [hr]) j).mpr hr
    have he : L l = .inl b := (h.left _ (by simp [hl]) l).mpr hl
    have hne : l ≠ i := by
      intro hh
      subst l
      exact (List.nodup_cons.mp hn).1 (by simp)
    have hrem := Remaining.after (i:=i) (j:=j) (a:=a) (vs:= (false,s.b₀ l)::vs) h hn
    obtain ⟨L',R',ht⟩ := ih hrem hn.tail.tail.tail.tail
    exact ⟨L',R',.more hf hz he hne ht⟩

theorem Segments.size (seq : Segments s x y k i vs ins outs) :
    vs.length + 1 = ins.length * 4 ∧ outs.length + 1 = ins.length := by
  induction seq with
  | done => simp
  | more _ _ _ _ ih => simp only [List.length_cons]; omega

variable [DecidableEq E]

include hp in
theorem TightRoute.ordered (ht : p.Valid s x y) (path : TightRoute p s x y mask vs) :
    vs.Pairwise (fun u v => p.rank (p.node s u) < p.rank (p.node s v)) := by
  induction path with
  | root => simp
  | @step a rest prev edge zero vis ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro w hw
    have dec := decrease hp ht edge zero
    rcases List.mem_cons.mp hw with h | h
    · subst w; exact dec
    · exact Nat.lt_trans dec ((List.pairwise_cons.mp ih).1 _ h)

include hp in
theorem TightRoute.paired (ht : p.Valid s x y)
    (path : TightRoute p s x y mask ((true,.inr k) :: vs)) :
    ∃ (i z : Fin r) (xs : List (V E r)) (ins outs : List E) (L' R' : Slots E r),
      s.b₀ i = .inr z ∧
      ((true,.inr k) :: vs).reverse = (false,s.b₀ i) :: xs ∧
      Segments s x y k i xs ins outs ∧
      Augment.Chain s.b₀ s.b₁ i L' R' ins outs ∧
      WMI.Cost.Trace.Tight c.w x y (.inr z) (.inr k) ins outs ∧
      vs.length + 1 = ins.length * 4 ∧ outs.length + 1 = ins.length := by
  obtain ⟨i,z,xs,hi,walk,he⟩ := path.splice Walk.stop
  have hrev : ((true,.inr k) :: vs).reverse = (false,s.b₀ i) :: xs := by
    rw [List.reverse_cons]; exact he.symm
  have nd : ((true,.inr k) :: vs).Nodup :=
    (path.ordered hp ht).imp (fun e => by intro h; subst_vars; omega)
  have hn : ((false,s.b₀ i) :: xs).Nodup := by rw [← hrev, List.nodup_reverse]; exact nd
  obtain ⟨ins,outs,seq⟩ := walk.segments hp
  obtain ⟨L',R',chain⟩ := seq.replay ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩ hn
  have len : vs.length = xs.length := by simpa using congrArg List.length hrev
  exact ⟨i,z,xs,ins,outs,L',R',hi,hrev,seq,chain,hi ▸ seq.tight hp,len.symm ▸ seq.size⟩

end WMI.GX.Net.Priority
