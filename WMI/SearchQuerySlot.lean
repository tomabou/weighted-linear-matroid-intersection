import WMI.SearchQueryIDs
import WMI.PivotIndexLine

/-! # Physical inverse slot dereference and exact packed product index ABI -/
namespace WMI.Search.QueryIDs
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b p n a d u k : ℕ} {s t y : State b} {v : Node} {xs : List Packet} {x : Packet}
variable {rows : Node → ℕ} {permute : Bool}

open WMI.PivotCache

variable {r : ℕ}

def idAt (rows : Node → ℕ) (xs : List Packet) (j : ℕ) :=
  if h : j < (Mask.queries xs).length then rows (Mask.queries xs)[j] else 0

theorem cell {ys : List ℕ} (h : Lanes.Written s d ys) (j : ℕ) (hj : j < ys.length) :
    s.mem (word b (d+j)) = word b ys[j] := by
  induction ys generalizing j d with
  | nil => contradiction
  | cons x xs ih =>
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [List.getElem_cons_succ,show d+(j+1)=d+1+j by omega]
      exact ih h.2 _ _

theorem gather (h : Args permute s p a u d xs rows) :
    let vs := Mask.queries xs
    ∃ t k, Exec (code permute) s k t ∧ k ≤ 16*xs.length+7 ∧
      IndexCopy.Index t d vs.length (idAt rows xs) ∧ Parser.Frame s t d vs.length ∧
      t.reg 224=word b vs.length ∧ t.reg 223=word b d := by
  obtain ⟨t,k,ex,price,tape,fr,count,base⟩ := exec h
  refine ⟨t,k,ex,price,?_,fr,?_,base⟩
  · intro j hj
    have eq := cell tape j (by rw [List.length_map];exact hj)
    rw [List.getElem_map] at eq
    rw [idAt,dite_eq_left hj];exact eq
  · rw [← count,word_round]

def physical (π : Fin r ⊕ Fin n ≃ Fin (r+n)) (map : ℕ → ℕ) (v : Node) : ℕ :=
  if h : Parser.label v < r+n then map (Labels.slot (π.symm ⟨Parser.label v,h⟩))
  else 0

theorem at_source (π : Fin r ⊕ Fin n ≃ Fin (r+n)) (map : ℕ → ℕ)
    {i : Fin r} (tag : Parser.label v = (π (.inl i)).val) :
    physical π map v = map i.val := by
  have hi : Parser.label v < r+n := tag.trans_lt (π (.inl i)).isLt
  rw [physical,dite_eq_left hi,show (⟨Parser.label v,hi⟩ : Fin (r+n)) = π (.inl i)
    from Fin.ext tag,Equiv.symm_apply_apply]
  rfl

structure Perm (permute : Bool) (s : State b) (r u d : ℕ) (map : ℕ → ℕ) : Prop where
  range : ∀ i<r, map i < r
  read : ∀ i<r, if permute then u+i < d ∧ s.mem (word b (u+i))=word b (map i)
    else i=map i

theorem basis {π : Fin r ⊕ Fin n ≃ Fin (r+n)} {map : ℕ → ℕ}
    (image : Labels.Image s k a π) (space : a+(r+n) ≤ d)
    (step : Perm permute s r u d map)
    (i : Fin r) (tag : Parser.label v = (π (.inl i)).val) :
    Slot permute s a u d v (physical π map v) := by
  rw [at_source π map tag]
  have := (π (.inl i)).isLt
  refine ⟨by omega,i.val,?_,step.read _ i.isLt⟩
  rw [tag];exact image.inv _

theorem query_mem (hv : v ∈ Mask.queries xs) : Packet.row v ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | frame | seed => exact List.mem_cons_of_mem _ (ih hv)
    | row u =>
      rcases List.mem_cons.mp hv with e|h
      · subst u;exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

end WMI.Search.QueryIDs

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Atom WMI.RAM
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Stage c F₀ F₁} {lo b base keys p d : ℕ} {s : State b} {J : Atom.Job} {caps : Budget}

open WMI.PivotCache WMI.Search.QueryIDs
variable {n a u k : ℕ} {q : Stage c (Fin n) F₁} {τ : (E ⊕ Fin r) ≃ Fin (r+n)}
variable {xs : List Packet} {permute : Bool} {map : ℕ → ℕ}

theorem query_slot (hτ : ∀ z, (τ z).val = q.p.tag z)
    (typed : ∀ x ∈ xs, q.Typed lo x)
    (image : PivotCache.Labels.Image s k a (q.q.v₀.labels.trans τ))
    (space : a+(r+n) ≤ d)
    (step : QueryIDs.Perm permute s r u d map)
    (v : Node) (hv : v ∈ Mask.queries xs) :
    let π := q.q.v₀.labels.trans τ
    Slot permute s a u d v (QueryIDs.physical π map v) ∧ QueryIDs.physical π map v < r ∧
    ∃ i : Fin r, v = .source false (q.p.tag (q.state.b₀ i)) ∧ QueryIDs.physical π map v=map i.val := by
  obtain ⟨i,j,_,slot,rfl⟩ := typed _ (query_mem hv)
  let π := q.q.v₀.labels.trans τ
  have tag : Parser.label (.source false (q.p.tag (.inr j))) = (π (.inl i)).val := by
    change q.p.tag (.inr j) = (τ (q.q.v₀.basic i)).val
    rw [hτ,q.q.grid.left,slot]
  have eq := at_source π map tag
  refine ⟨basis image space step i tag,eq.trans_lt (step.range _ i.isLt),i,?_,eq⟩
  rw [slot]

end WMI.GX.Net.Priority.Stage
