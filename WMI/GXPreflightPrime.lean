import WMI.GXPreflightClinic
import WMI.SearchDynamicGeometry

/-! # Registers and tapes consumed at survey entry -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

variable {start stride : ℕ}

open WMI.Search.LeafCursor WMI.Search.Nested.Dispatch
open WMI.Search.Build (Grid Breaks ModeImage)
open WMI.Search.Build.ModeInput
variable [DecidableEq E] [DecidableEq F] {arc hh : ℕ} {G : Search.Build.Grid b} {xs : List Cuts.Key}

open WMI.Search.Build.Band WMI.GX.Net.Lane
variable {ρ : Equiv.Perm (Fin r)} {pts : List Native.Point} {cs : List ℕ}
set_option maxRecDepth 4096

open WMI.Search.Build.Rebase.DynamicLayout 
variable {w : ℕ}

/-- Frozen pilot of one cap-local Step, reconstructed before each attempt.
Parameter w is the exponent in PanelLease, not the word size. -/
structure Primed (P : Engines e η g h) (H w : ℕ) (perm : Shift r n)
    (u : Stage c E E) (B : Twin.Book F r n) (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n))
    (σ : E ≃ Fin (n+r)) (ρ : Equiv.Perm (Fin r)) (s : State b)
    (G : Search.Build.Grid b) (a : ℕ) (cs : List ℕ) : Prop where
  request : Clinic.Request u π (VBank.Z P r n H perm) ρ B σ σ s a (P.cell n+5)
    (ReverseMirror.Place.map P n) (Cuts.total r) G
  ports : Clinic.Entry s a r n (Cuts.total r) (P.cell n+5) ((VBank.Z P r n H perm).data false).map
    ((VBank.Z P r n H perm).data true).map (SlotsInit.index true r n)
    (ReverseMirror.Place.map P n) (SlotsInit.inv false r n)
  values : Clinic.Fields P B s H perm
  cuts : Cuts.Image s a (a+headerDelta r (Seed.cols r n)) (headerStride r (Seed.cols r n) b) cs
  breaks : Breaks G cs (2*u.q.top+2)
  scarce : ∀ side j, Cuts.scarce u.p u.state side j ∈ cs
  length : cs.length=Cuts.total r
  start : s.reg 36=word b (a+count r (Seed.cols r n) b+WMI.Search.Build.Rebase.DynamicLayout.dist r)
  step : s.reg 37=word b (WMI.Search.Build.Rebase.DynamicLayout.step r (Seed.cols r n) b (Seed.cols r n+b) w)
  height : s.reg 38=word b (Cuts.height r)
  total : s.reg 39=word b (Cuts.total r)
  planes : s.reg 135=word b (Lane.planes r)
  bits : s.reg 136=word b b
  lanes : s.reg 137=word b (2^H)
  depth : s.reg 138=word b H
  slab : s.reg 139=word b (WMI.Search.Build.PanelLease.slab (Seed.cols r n+b) w)
  span : s.reg 140=word b (WMI.Search.Build.PanelLease.extent (Seed.cols r n+b) w)
  dyad : s.reg 145=word b (2^((b-1).log2))
  head : s.reg 222=word b (a+headerDelta r (Seed.cols r n))
  stride : s.reg 223=word b (headerStride r (Seed.cols r n) b)
  keyLoc : s.reg 225=word b (keybase r n+1)
  dist : s.reg 155=word b (WMI.Search.Build.Rebase.DynamicLayout.dist r)
  lo : s.reg 158=word b a
  order : G.height=Cuts.height r
  size : G.n=Seed.cols r n
  mode : ∃ pts, ModeImage G s (Clinic.beginSlots a r n) u cs pts
  atoms : G.atoms=a+30*Seed.cols r n

end WMI.PivotCache.Rebase.Register.Preflight
