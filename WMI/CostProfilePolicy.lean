import WMI.CostProfileResident

/-! Static geometry and the precise remaining residual callback
contract for the recursive wide-profile RAM driver. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.TensorPrune.Order WMI.TensorPrune.Residual
open WMI.Cost.Merge (OrderedTape)
variable {F : Type} [Field F] {b q i h p d n cap bound src bits : ℕ}
variable {s : State b} {g : Layout} {W : Word b → Prop}

abbrev Validity (b : ℕ) :=
  (i h p d src : ℕ) → (Word b → Prop) → Prop

structure Scope (e : F ≃ Fin q) (g : Layout) (b bits cap bound i h p d src : ℕ)
    (W : Word b → Prop) : Prop where
  room : Room b i h p d
  positive : 0 < i
  nodes : (i+1)*2^h ≤ bound
  cell : i<bound
  size : height h≤cap
  metaTop : p+h≤g.metadata
  maskTop : p≤g.mask
  tapeTop : p≤g.out i
  srcFit : src+height h*rowWords g q≤2^b
  srcStack : src+height h*rowWords g q≤p ∨ p+h≤src
  srcMeta : src+height h*rowWords g q≤g.metadata ∨ g.metadata+bound≤src
  watchStack : WatchApart W p h
  watchAlias : 0 < h → ∀ a : Word b, W a → a.val≠g.ptr (2*i)
  watchMerge : 0<h → ∀ a : Word b, W a → a.val<g.out i ∨ g.out i+height h+1≤a.val
  watchLeaf : h=0 → ∀ a : Word b, W a → (a.val<g.mask ∨ g.mask+g.packets≤a.val) ∧
      (a.val<g.out i ∨ g.out i+2≤a.val)
  leafRoom : h=0 → WMI.Cost.Leaf.PackedRoom e b src g.mask g.packets g.lanes g.columns (g.out i) bits

structure Policy (e : F ≃ Fin q) (g : Layout) (b bits cap bound : ℕ) where
  valid : Validity b
  arena : Arena g b cap bound
  half : g.half=2^bits
  cols : g.columns≤2^b
  scope : ∀ {i h p d src W}, valid i h p d src W → Scope e g b bits cap bound i h p d src W
  left : ∀ {i h p d src W}, valid i (h+1) p d src W →
    valid (2*i) h (p+1) (d+1) src (keepParent g q i src (height (h+1)) W)

theorem Scope.children {e : F ≃ Fin q}
    (S : Scope e g b bits cap bound i (h+1) p d src W) : 2*i+1<bound := by
  have hh : 2≤2^(h+1) := by rw [Nat.pow_succ];have := Nat.two_pow_pos h;omega
  have H := (Nat.mul_le_mul_left (i+1) hh).trans S.nodes
  rw [Nat.mul_two] at H
  omega

theorem Header.push (H : Header g s) : Header g (execute push s) :=
  ⟨H.metadata,H.tapes,H.slots,H.packets,H.lanes,H.width,H.mask,H.half⟩
theorem Header.right (H : Header g s) : Header g (execute right s) :=
  ⟨H.metadata,H.tapes,H.slots,H.packets,H.lanes,H.width,H.mask,H.half⟩
theorem Header.mark (H : Header g s) : Header g (execute mark s) :=
  ⟨H.metadata,H.tapes,H.slots,H.packets,H.lanes,H.width,H.mask,H.half⟩
theorem Header.turn (H : Header g s) : Header g (execute turn (execute inspect s)) :=
  ⟨H.metadata,H.tapes,H.slots,H.packets,H.lanes,H.width,H.mask,H.half⟩
theorem Header.pop (H : Header g s) : Header g (execute pop (execute inspect s)) :=
  ⟨H.metadata,H.tapes,H.slots,H.packets,H.lanes,H.width,H.mask,H.half⟩

/-- At each internal node the only still external instructions are the
residual code: recover an agreeing transform, materialize its actual
right matrix/metadata, preserve the chosen left tape and promised
observations, and pay the stated fee. No choice of a preloaded control
trace, selected indices, or destination contents is part of the ABI. -/
def ResidualContract (e : F ≃ Fin q) (g : Layout) (P : Policy e g b bits cap bound)
    (residual : Cmd) (fee : ℕ → ℕ) :=
  ∀ {i h p d src W s} {M : Matrix (Fin (height h+height h)) (Fin g.columns) F}
    {S : Finset (Fin g.columns)},
    P.valid i (h+1) p d src W →
    Header g s → Cursor s i (h+1) (p+1) (d+1) 1 →
    Resident e s g i src M →
    Plan h (top M) S → OrderedTape s (g.out (2*i)) S →
    ∃ (t : State b) (k src' : ℕ) (L : (Fin (height h) → F) →ₗ[F] (Fin (height h) → F)),
    ∃ _ : OrderedTape t (g.out (2*i)) S,
      Exec residual s k t ∧ k≤fee h ∧ Header g t ∧ Keep W (p+1) s t ∧
      (∀ j ∈ S, col (bottom M) j = L (col (top M) j)) ∧
      Resident e t g (2*i+1) src' (Matrix.of fun j x => lower (col (top M)) (col (bottom M)) L x j) ∧
      P.valid (2*i+1) h (p+1) (d+1) src' (keepLeft g i (height h) W)

def callbackBill (g : Layout) (bits : ℕ) (fee : ℕ → ℕ) : ℕ → ℕ
  | 0 => 22*g.packets+9*(bits+1)+44
  | h+1 => 2*callbackBill g bits fee h+fee h+17*height (h+1)+22

end WMI.Cost.ProfileDriver

