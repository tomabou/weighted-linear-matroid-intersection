import WMI.SearchTreeSupply
import WMI.SearchLeafMateGate
import WMI.SearchEdits

/-!
# Directed mate modes computed from the signed price words

Even unused token colors are classified correctly. Dummy labels have no
mate; matched real elements admit precisely the backwards mate; free
ones admit the forwards mate iff their reduced cost is zero.
-/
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

def gate (A : Priority.Stage c F₀ F₁) (i : Bool) : E ⊕ Fin r → Bool
  | .inr _ => false
  | .inl e => MateGate.gate (decide (matched A.state e)) true i (c.w e)
    ⟨A.x (.inl e),0,false⟩ ⟨-A.y (.inl e),0,false⟩

theorem gate_exact (A : Priority.Stage c F₀ F₁) (i : Bool) (z : E ⊕ Fin r) :
    A.q.graph.mate i (A.p.tag z) = gate A i z := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro edge
    obtain ⟨a,arc,tight,src,_⟩ := (Priority.adj_iff A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut).mp edge
    cases arc with
    | back e hm =>
      simp only [Net.back,Priority.node,ite_eq_left hm,Node.target.injEq] at src
      have eq := A.p.inj src.2
      rw [←eq,←src.1]
      simp [gate,MateGate.gate,hm]
    | forward e hm =>
      simp only [Net.forward,Priority.node,ite_eq_right hm,Node.target.injEq] at src
      have eq := A.p.inj src.2
      rw [←eq,←src.1]
      have floor := A.q.hp.lower e
      simp only [Net.forward] at tight
      simp [gate,MateGate.gate,hm]
      omega
    | left e j hm _ =>
      change A.p.node A.state (false,A.state.b₀ j)=.target i (A.p.tag z) at src
      rw [A.p.basic_left] at src
      cases src
    | right e j hm _ =>
      simp [Net.right,Priority.node,hm] at src
  · cases z with
    | inr => simp [gate]
    | inl e =>
      cases i
      · simp [gate,MateGate.gate]
        intro free steady
        exact Priority.mate_forward A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut free (by omega)
      · simp [gate,MateGate.gate]
        exact Priority.mate_back A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut

def point (A : Priority.Stage c F₀ F₁) (i : Bool) (z : E ⊕ Fin r) : Native.Point :=
  ⟨A.p.tag z,i,A.p.t i (A.p.tag z),A.p.t (!i) (A.p.tag z),gate A i z⟩

end WMI.Search.Build
