import WMI.SearchTreeSupply
import WMI.SearchCutoffSilent
import WMI.SearchLeafNative

/-! # The monotone separator cursor selects exactly the enclosing leaf -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}
open WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.LeafCursor

def located (xs : List ℕ) (rank u : ℕ) :=
  (u∈xs ∨ u=0) ∧ u≤rank ∧ ∀ v∈xs, v≤rank → v≤u

structure Breaks (G : Grid b) (xs : List ℕ) (top : ℕ) : Prop where
  length : xs.length=2^G.height
  sorted : xs.Pairwise (·≤·)
  index : G.cut=fun j => (xs[j]?).getD top
  ceiling : ∀ u∈xs, u≤top

variable {ds : List ℕ} {tgt : ℕ}

theorem Breaks.at_index (hs : Breaks G ds top) (hj : j<2^G.height) :
    G.cut j=ds[j]'(by rw [hs.length];exact hj) := by
  simp only [hs.index,List.getElem?_eq_getElem (show j<ds.length by rw [hs.length];exact hj)]
  rfl

theorem Breaks.exclusive (hs : Breaks G ds top) : G.cut (2^G.height)=top := by
  simp only [hs.index,List.getElem?_eq_none hs.length.le]
  rfl

theorem Breaks.increasing (hs : Breaks G ds top) (i j : ℕ) (le : i≤j) (hi : j≤2^G.height) :
    G.cut i≤G.cut j := by
  rcases lt_or_eq_of_le le with lt|rfl
  · rw [hs.at_index (lt.trans_le hi)]
    rcases lt_or_eq_of_le hi with l|rfl
    · rw [hs.at_index l];exact List.pairwise_iff_getElem.mp hs.sorted _ _ _ _ lt
    · rw [hs.exclusive];exact hs.ceiling _ (List.getElem_mem _)
  · exact le_rfl

theorem Breaks.encloses (hs : Breaks G ds top) (hj : j<2^G.height)
    (q : located ds tgt a) (lo : G.cut j≤tgt) (hi : tgt<G.cut (j+1)) : a=G.cut j := by
  obtain ⟨own,up,yes⟩ := q
  have gap := Cuts.consecutive ds hs.sorted top (⟨j,by rwa [hs.length]⟩ : Fin ds.length)
  have mem : G.cut j∈ds := by rw [hs.at_index hj];exact List.getElem_mem _
  have lower := yes _ mem lo
  rcases own with source|rfl
  · have absent : ¬(G.cut j<a ∧ a<G.cut (j+1)) := by
      rw [hs.at_index hj,hs.index]
      exact gap a source
    omega
  · omega

theorem Breaks.silent (hs : Breaks G ds top) (hj : j<2^G.height)
    (scarce : ∀ i z, Cuts.scarce A.p A.state i z ∈ ds)
    (on : On A.q.graph f) (cut : f.cut=G.cut j) :
    Atom.Silent f (G.cut (j+1)) := by
  let a : Fin ds.length := ⟨j,by rwa [hs.length]⟩
  have theorem₀ := Cuts.directory_atom A.q.hp A.q.ht A.q.hl (mask:=A.q.mask)
    ds hs.sorted top a scarce
  have here : f.cut=ds[a] := cut.trans (hs.at_index hj)
  have above : G.cut (j+1)=Cuts.upperOf ds top a.val := by rw [hs.index];rfl
  intro i w lo hi
  rw [above,on.rank] at hi
  rw [here,on.rank] at lo
  have low := theorem₀ i w lo hi
  change f.row (suffixAt f f.cut) i w=[] 
  rw [on.tail,here]
  unfold Frozen.row
  have edge (v : ℕ) : f.edge i w v=A.q.graph.edge i w v := by
    rw [Frozen.edge,Frozen.edge,on.adjacency,on.spent]
  simp only [edge]
  exact low

end WMI.Search.Build
