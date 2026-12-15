import WMI.GXDialCost
import WMI.GXController

/-!
# Scalar static search on the actual restart graph

There is a single adjacency-table insertion for each arc and one seed
attempt per vertex. The normalised bill also counts one support probe
per matrix position, a membership/placement budget for each vertex
and one per threshold. The table setup here is semantic. This is the
scalar branch only: scalar enumeration does not pay for packed lanes.
-/
namespace WMI.GX.Net
open WMI.GX.Dist

variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r} {labels : List E}

def vertices (labels : List E) (r : ℕ) : List (V E r) :=
  let all := labels.map Sum.inl ++ (List.finRange r).map Sum.inr
  all.map (fun z => (false,z)) ++ all.map (fun z => (true,z))

theorem vertices_length (labels : List E) (r : ℕ) :
    (vertices labels r).length = 2*(labels.length+r) := by simp [vertices,two_mul,Nat.add_assoc]

theorem vertices_cover (hl : ∀ e, e ∈ labels) (v : V E r) : v ∈ vertices labels r := by
  rcases v with ⟨i,e|k⟩ <;> cases i <;> simp [vertices,hl]

theorem edge_span {α β : Type} (g : α → List β) (xs : List α) (n : ℕ)
    (h : ∀ a, (g a).length ≤ n) :
    (xs.flatMap g).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul,
      Nat.add_comm (g x).length]
    exact Nat.add_le_add ih (h x)

variable [DecidableEq E] [DecidableEq K]

theorem edge_count (s : c.At) (x y : Labels E r) (labels : List E) :
    (edges s x y labels).length ≤ labels.length * (1 + 2*r) := by
  unfold edges
  apply edge_span
  intro e
  split
  · simp
  · rw [List.length_cons,Nat.add_comm 1,Nat.mul_comm 2]
    apply Nat.add_le_add_right
    refine (edge_span _ _ 2 ?_).trans (by simp)
    intro i
    split <;> split <;> simp

def bucket (s : c.At) (x y : Labels E r) (labels : List E) : ℕ × Dial.State (V E r) :=
  Dial.solve (5*r+1) (initial s) (vertices labels r) (edges s x y labels)

def scalarEvents (s : c.At) (x y : Labels E r) (labels : List E) :=
  let vs := (vertices labels r).length
  let es := (edges s x y labels).length
  (5*r+1) + 2*vs + labels.length*(1+2*r) + es + (bucket s x y labels).1

theorem bucket_exact [Fintype E] (s : c.At) (x y : Labels E r) (hl : ∀ e, e ∈ labels) :
    (bucket s x y labels).2.label = run (edges s x y labels) (initial s) (Fintype.card (V E r)) ∧
      scalarEvents s x y labels ≤ 6 + 16*r + 10*labels.length + 8*labels.length*r := by
  have ha (v : V E r) : initial s v ≤ 5*r+1 := by
    rcases initial_cases s v with h|h <;> omega
  obtain ⟨he,hb⟩ := Dial.exact (vertices_cover hl) ha (edges s x y labels)
  refine ⟨he,?_⟩
  unfold scalarEvents bucket
  dsimp only
  rw [vertices_length] at hb ⊢
  have hc := edge_count s x y labels
  linarith

theorem scalar_bound [Fintype E] (s : c.At) (x y : Labels E r)
    (hl : ∀ e, e ∈ labels) (hr : 0 < r) (hn : r ≤ labels.length) :
    scalarEvents s x y labels ≤ 40*labels.length*r := by
  have h := (bucket_exact s x y hl).2
  have h' := Nat.le_mul_of_pos_right labels.length hr
  linarith

namespace Priority.Stage
open WMI.Search
variable [Fintype E] {F₀ F₁ : Type}
variable {a b : Stage c F₀ F₁} {cap : ℕ} {es : List Event}

theorem Restart.bucket (h : a.Restart b cap es) :
    let xe := a.p.editedLeft a.state es a.x
    let ye := a.p.editedRight a.state es a.y
    let pe := a.p.editedPriority a.q.top es
    let d := (Net.bucket a.state xe ye a.q.labels).2.label
    ∃ D : ℕ, 0 < D ∧ D < 5*r+1 ∧
      (∃ i k, a.state.b₁ i = .inr k ∧ d (true,.inr k) = D) ∧
      (∀ i k, a.state.b₁ i = .inr k → D ≤ d (true,.inr k)) ∧
      b.state = a.state ∧ b.delta = a.delta + D ∧
      b.p = pe.next a.q.labels d (a.q.top + es.length) D ∧
      b.x = lowerPrice xe (fun z => d (false,z)) D ∧
      b.y = raisePrice ye (fun z => d (true,z)) D ∧
      scalarEvents a.state xe ye a.q.labels ≤ 6 + 16*r + 10*a.q.labels.length + 8*a.q.labels.length*r := by
  intro xe ye pe
  obtain ⟨he,hb⟩ := bucket_exact a.state xe ye a.q.hl
  rw [he]
  obtain ⟨_,_,D,hD,hmax,hmin,hall,hs,hd,hp,hx,hy,_⟩ := h
  exact ⟨D,hD,hmax,hmin,hall,hs,hd,hp,hx,hy,hb⟩

end Priority.Stage
end WMI.GX.Net
