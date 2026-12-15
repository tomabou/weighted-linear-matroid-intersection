import WMI.SearchTreePanels

/-! # All nested `Valid` obligations from one pair of physical panel banks -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}

set_option maxHeartbeats 1600000 in
theorem valid (size : Sized G U d) (closed : Closed g V)
    (tab : Tables G g V s d) (panels : Panels G V g s left right caps U d)
    (loc : PlaceAt G d h j p) (cut : f.cut=G.cut j)
    (pass : Track g f V (G.cut (j+2^h)) h U xs) :
    Nested.Dispatch.Valid (Dual.bus b left right Trials.shield) s d G.ranks caps (plan G h j p) f p xs := by
  induction h generalizing p j f xs with
  | zero =>
    rw [plan,Nested.Dispatch.Valid]
    exact leaf_fit size tab loc cut pass
  | succ h ih =>
    have hi := loc.between.1
    have room := loc.between.2.2
    rw [Nat.pow_succ] at hi
    rw [final_end] at room
    have high := size.spanFit
    have one : 0<(2:ℕ)^h := Nat.pow_pos (by decide)
    have inc : f.cut≤G.cut (j+2^h) := by
      rw [cut]
      exact size.increasing _ _ (by omega) (by omega)
    have childHi := pass.upper inc
    rw [show j+2^(h+1)=j+2^h+2^h by rw [Nat.pow_succ];omega] at childHi
    have childLo := pass.lower closed (G.cut (j+2^h)) caps
    have sz₁ := pass.size
    have sz₂ := pass.children closed (G.cut (j+2^h)) caps
    have ranksHi := pass.base.rank
    have up : ∀ x∈xs, Pull.Item s G.ranks d (Nested.high f (G.cut (j+2^h))).rank x := by
      change ∀ x∈xs, Pull.Item s G.ranks d f.rank x
      rw [ranksHi]
      exact fun _ hx => tab.priced _ (pass.nodes _ hx)
    have down : ∀ x∈insertions f (G.cut (j+2^h)) xs caps, Pull.Item s G.ranks d f.rank x := by
      rw [ranksHi]
      exact fun _ hx => tab.priced _ (sz₂.2.1 _ hx)
    rw [plan,Nested.Dispatch.Valid]
    refine ⟨inc,by omega,?_,ih loc.hi rfl childHi,?_,?_,ih loc.lo cut childLo⟩
    · refine route_fit (f:=Nested.high f (G.cut (j+2^h))) (caps:=caps) size (by omega) ?_ (by omega) up
        (size.small _ (by omega)) (by omega) (childHi.output closed caps)
      rw [high_end]
    · rw [stop,high_end]
      exact panels.next size closed loc cut pass
    · have length := sz₂.1
      unfold escrow at sz₁
      refine route_fit (f:=f) (xs:=insertions f (G.cut (j+2^h)) xs caps) (caps:=caps) size (by unfold middle;omega) ?_ (by rw [final_end];omega) down
        (by rw [cut];exact size.small j (by omega)) ?_ (childLo.output closed caps)
      · rw [lower_end,final_end]
      · exact length.trans (by omega)

end WMI.Search.Build
