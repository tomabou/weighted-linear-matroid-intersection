import WMI.PivotRegisterControl
import WMI.PivotTwinDualEnter

/-!
# The lease between packed activation and online epochs

Only the immutable Step directory is abstracted by an invariant. Its
storage is separated from the three saved outer words, the two active
mask arrays, and all read/write numerical leases. Its tag convention
must survive a successful exchange on the very same memory.
-/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins
variable {orig : State b} {C : Calls} {K : ℝ}
abbrev Shift (r n : ℕ) := Bool → Fin (Seed.cols r n) ≃ Fin (Seed.cols r n)

variable [DecidableEq F]

structure Directory (P : Engines e η g h) (m : Match A d (i+1)) (b H : ℕ) where
  ok : TwinDual.Layout r n → Solver.Phase m → (Word b → Word b) → Prop
  read : ∀ {Z u} {before after : Word b → Word b}, ok Z u before →
    (∀ x : Word b, stop Z q H ≤ x.val → x.val < P.cell n-2 → after x = before x) →
    ok Z u after
  hit : ∀ {Z u z cap es mem}, ok Z u mem → u.Commit z cap es → ok Z z mem

variable {G : Directory P m b H} {perm : Shift r n}

structure Live (G : Directory P m b H) (orig : State b) (Z : TwinDual.Layout r n) (hb : 2^H≤b)
    (y j : ℕ) (u : Solver.Phase m) (B : Twin.Book F r n) (s : State b) : Prop where
  ready : Ready P Z H hb y j u B s
  data : Values m s
  pins : Image orig s (P.cell n)
  keys : Z.keys=ptr 8 n
  gap : stop Z q H+2≤P.cell n
  directory : G.ok Z u s.mem

/-- Input of activation: the forward planes and physical maps only. -/
structure Forward (G : Directory P m b H) (orig : State b) (hb : 2^H≤b)
    (u : Solver.Phase m) (B : Twin.Book F r n) (perm : Shift r n) (s : State b) : Prop where
  bare : Cold.Enter.Bare P B s H hb perm
  empty : B.Empty
  aligned : Official B u
  values : Values m s
  keys : ∃ f, Edit.Initial u s (keybase r n) f
  directory : G.ok (PlaceFixed.layout P r n H perm) u s.mem
  pins : Image orig s (P.cell n)
  lanes : s.reg 247=word b (2^H)
  depth : s.reg 246=word b H

structure Cap (P : Engines e η g h) (r n H b y : ℕ) : Prop where
  lanes : 2^H≤n+2
  array : P.cell n+5+(n+r+r)≤ptr y n
  fit : ptr y n+3*r<2^b
  text : (Cold.Enter.code P).span<2^b

def dualCost (P : Engines e η g h) (r n H : ℕ) :=
  Cold.Meta.ticks g h (PlaceFixed.edge P)+Cold.fee q r n H g h 8

def activate (P : Engines e η g h) (y j : ℕ) (mode : Mode) :=
  Cmd.seq (Cold.Enter.code P) (fresh P.reserve y j mode)

theorem activated {mode : Mode} (ha : A.admissible d) (dim : Cap P r n H b y)
    (F : Forward G orig hb u B perm s) (counter : orig.reg 190=word b i)
    (U : Stamp u) (mask : u.q.mask=u.p.freshMask u.q.labels) (cut : u.q.cut=0)
    (data : StateIn s r n u.state.deficit 0 u.q.top (P.cell n) mode)
    (none : mode≠.win) (j : ℕ) :
    ∃ t k, Exec (activate P y j mode) s k t ∧
      k+1≤dualCost P r n H+cost P.reserve y j mode+ResetMask.length r (n+r) ∧
      Live G orig (PlaceFixed.layout P r n H perm) hb y j u B t ∧
      ∀ x : Word b, x.val<SlotsInit.stop r n → t.mem x=s.mem x := by
  let Z := PlaceFixed.layout P r n H perm
  obtain ⟨v,k,run,_,paid,I,fr,_⟩ := Cold.Enter.exec F.bare F.empty F.lanes F.depth dim.text
  have gap : stop Z q H+2≤P.cell n := by
    have t := PlaceFixed.stops_before_spill P F.bare.room.old dim.lanes perm
    change stop Z q H+4≤P.cell n at t
    omega
  have bot : SlotsInit.stop r n ≤ stop Z q H := I.room.slots_low
  have above := dim.fit
  have array := dim.array
  have fit : P.cell n<2^b := by omega
  have E : Place P Z H b y := ⟨by omega,array,above⟩
  have V : StateIn v r n u.state.deficit 0 u.q.top (P.cell n) mode := by
    cases mode with
    | boot => exact ⟨I.rows,I.cols,data.values⟩
    | win => exact (none rfl).elim
    | miss =>
      have hw := word_exact (b:=b) (show P.cell n+4<2^b by omega)
      refine ⟨I.rows,I.cols,?_⟩
      simp only
      rw [fr _ (.inr (show stop Z q H≤_ by omega))]
      simpa only using data.values
  have digit : Twin.Spill.Parked v P.reserve n (word b i) := by
    change v.mem (word b (P.cell n))=_
    rw [fr _ (.inr (show stop Z q H≤_ by rw [word_exact fit];omega)),F.pins.1,counter]
  have lt : Seed.limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  obtain ⟨f,keys⟩ := F.keys
  have K := keep_initial (t:=v) U keys (E.low I) (fun x hx => fr x (.inl (hx.trans_le lt)))
  obtain ⟨t,post,A,keep⟩ := reset ha E I (Twin.Book.clean F.empty) F.aligned U K digit mask cut V j
  have low (x : Word b) (h : x.val<SlotsInit.stop r n) : t.mem x=s.mem x :=
    (keep x (.inl (by omega))).trans (fr _ (.inl h))
  have stable (x : Word b) (h : stop Z q H≤x.val) (upper : x.val≤P.cell n) : t.mem x=s.mem x :=
    (keep x (.inl (by omega))).trans (fr _ (.inr h))
  have key := tape_low r n
  refine ⟨t,_,.seq run post,?_,⟨A, data_keep F.values (E.low I) (fun x hx => low x (by omega)),
    F.pins.move (fun x l h => stable x (by omega) h) fit,PlaceFixed.key_slot P perm,gap,
    G.read F.directory (fun x l h => stable x l (by omega))⟩,low⟩
  · unfold dualCost;omega

end WMI.PivotCache.Rebase.Register
