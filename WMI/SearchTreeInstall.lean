import WMI.SearchTreeValid

/-!
# Construction of the clipped dispatcher certificate

All recursive logical obligations are discharged once from the finite
supply of real vertices, the slot tables and the two numerical banks.
A fresh stride per potential leaf is a space allocation only; no bulk
zero-fill of this address range is charged as a machine instruction.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}

structure Supply (G : Grid b) (V : Seen) (g : Frozen) (ss : List Seed) (U : ℕ) : Prop where
  closed : Closed g V
  roots : ∀ x∈ss, Stack.forget x.2∈V
  high : ∀ v∈V, g.rank v < G.cut (2^G.height)
  size : (2*ss.length+escrow g V)*2^G.height ≤ U
  zero : G.cut 0=0

structure Initial (s : State b) (p pc : ℕ) (ss : List Seed) (caps : Budget) : Prop where
  ptr : s.reg 142=word b p
  count : s.reg 152=word b ss.length
  seeds : SeedRAM.Tape s p ss
  low : p+3*ss.length ≤ pc
  cap₀ : s.reg 90=word b (caps false)
  cap₁ : s.reg 91=word b (caps true)
  capFit : ∀ i, caps i<2^b

theorem constructed (source : Source G s d pc) (size : Sized G U d)
    (supply : Supply G V g ss U) (initial : Initial s p pc ss caps)
    (data : ∀ t, Zone Trials.shield pc d s t →
      Tables G g V t d ∧ Panels G V g t left right caps U d) :
    Installed G left right s pc p d g ss caps := by
  have track := track_root g G.height supply.roots supply.high supply.size
  have xl := track.size
  rw [roots_length] at xl
  have yl := track.output supply.closed caps
  have gap := size.gap
  have lim := size.spanFit
  obtain ⟨lo,hi⟩ := start_in G d G.height 0
  refine ⟨source,supply.zero,initial.ptr,initial.count,initial.seeds,initial.low,?_,
    initial.cap₀,initial.cap₁,initial.capFit,?_,?_,by omega,(data s ?_).2.width,?_⟩
  · unfold Grid.tree;omega
  · rw [Grid.tree,dst,stop]
    omega
  · rw [Grid.tree,stop]
    omega
  · exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  · intro t fr
    obtain ⟨tab,panels⟩ := data t fr
    exact valid size supply.closed tab panels .root supply.zero.symm (by simpa using track)

end WMI.Search.Build
