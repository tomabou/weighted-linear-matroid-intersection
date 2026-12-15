import WMI.SearchTreeBanks
import WMI.SearchTreeModes

/-!
# Numeric, ranked, clipped DFS from actual storage, without script advice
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
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache
variable {side : Bool} {C : Slots b} {B : Panel b} {M : Gather.Meta}
variable {vs : Seen} {enc : K ≃ Fin q} {rows : Node → ℕ} {out : ℕ}
open WMI.PivotCache.Seed WMI.Search.Gather WMI.Search.Gather.Numeric
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
variable {γ γ' H ub bb addr before amount : ℕ} {η : ℝ} {P : Twin.Engines enc η γ γ'}
variable {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {hb : 2^H≤b}
variable {T : Site} {inner : Cmd}
open WMI.Search.LeafCursor

variable {pts : List Native.Point} {ds : List ℕ}

structure ResidentPlan (P : Twin.Engines enc η γ γ') (A : Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (ρ : Equiv.Perm (Fin r))
    (book : Twin.Book K r n) (Z : TwinDual.Layout r n)
    (s : State b) (G : Grid b) (left right : Cmd) (caps : Budget)
    (H ub bb U d pc : ℕ) : Prop where
  slots : 12*U+8*G.n+G.offset+2 ≤ G.step
  room : G.out d+2*U<2^b
  adequate : (32*(A.q.labels.length+r)+1)*2^G.height≤U
  initial : G.cut 0=0
  ceiling : 2*A.q.top+1<G.cut (2^G.height)
  corners : ∀ i, i<2^G.height → G.cut i<2^b
  static : ∃ ds pts, Breaks G ds (G.cut (2^G.height)) ∧
    (∀ i z, Cuts.scarce A.p A.state i z∈ds) ∧
    ∀ t, Zone Trials.shield pc d s t → ModeImage G t d A ds pts ∧
      ActivePanels P A π ρ book Z t G left right caps H ub bb U d

theorem ResidentPlan.install
    (live : ResidentPlan P A π ρ book Z s G left right caps H ub bb U d pc)
    (source : Source G s d pc)
    (start : Initial s p pc (A.q.active lo) caps) :
    Installed G (Numeric.command false enc left) (Tall.probe enc right) s pc p d
      A.q.graph (A.q.active lo) caps := by
  obtain ⟨ds,pts,br,scarce,data⟩ := live.static
  have size : Sized G U d := ⟨live.slots,live.room,br.increasing,live.corners⟩
  refine constructed source size (supply_valid A lo live.ceiling live.initial live.adequate)
    start ?_
  intro t fr
  obtain ⟨modes,panels⟩ := data _ fr
  exact ⟨modes.tables br scarce,panels.panels size⟩

end WMI.Search.Build

