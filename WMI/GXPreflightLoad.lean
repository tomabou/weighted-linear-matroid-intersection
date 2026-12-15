import WMI.GXPreflightPrime
import WMI.SearchDynamicPrologue

/-! # Restore all survey fields from the actual frozen image -/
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

def loader (P : Engines e η g h) (w : ℕ) := Cmd.seq (post w) (Clinic.fields P)

omit [DecidableEq E] [DecidableEq F] in
theorem Base.input (A : Base P H hb perm u B π σ ρ s)
    (hdr : s.reg 165=word b arc) (trial : s.reg 170=word b cap)
    (R : Envelope lo r n b) (Z : Place G lo n r arc) :
    WMI.Search.Build.Rebase.DynamicLayout.Input s r n arc H cap := by
  have I := A.live.primal.axes
  have lim := Z.limit
  have ht := Cuts.small I.room.old.pos
  have wide := R.span
  refine ⟨I.rows,I.cols,hdr,trial,(I.one false).refresh.depth,hb,?_,?_⟩
  · unfold Radix.baseBits at wide;omega
  · unfold area Seed.cols at lim;omega

omit [DecidableEq E] [DecidableEq F] in
theorem load_keep
    (fr : ∀ x, WMI.Search.Build.Rebase.DynamicLayout.Keep x → t.reg x=s.reg x)
    (fr' : ∀ j, Clinic.stay j → v.reg j=t.reg j)
    (x : Reg) (h : WMI.Search.Build.Rebase.DynamicLayout.Keep x) : v.reg x=s.reg x := by
  refine (fr' x ?_).trans (fr x h)
  unfold WMI.Search.Build.Rebase.DynamicLayout.Keep Trials.shield at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Clinic.stay <;> decide

theorem load_exec (A : Base P H hb perm u B π σ ρ s)
    (D : Done u s G lo n (lo+headerDelta r (Seed.cols r n)) (headerStride r (Seed.cols r n) b)
      (area lo r n) cs pts)
    (R : Envelope lo r n b) (Z : Place G lo n r arc) (ceiling : 2*u.q.top+2<2^b)
    (hL : 2^H≤n+2) (low : P.cell n+5+(n+r+r)≤lo) (fit : Clinic.head lo r n<2^b)
    (hdr : s.reg 165=word b arc) (trial : s.reg 170=word b cap)
    (lhs : s.reg 178=word b (SlotsInit.inv false r n))
    (rhs : s.reg 179=word b ((VBank.Z P r n H perm).data true).map)
    (idx : lo=entry b r n arc w cap) :
    ∃ t, Exec (loader P w) s ((geoTicks r b w+3)+Clinic.fieldsFee P) t ∧
      Primed P H w perm u B π σ ρ t G lo cs ∧ t.mem=s.mem ∧
      ∀ x, WMI.Search.Build.Rebase.DynamicLayout.Keep x → t.reg x=s.reg x := by
  obtain ⟨v,F,H₀,hv,fr⟩ := post_exec (A.input hdr trial R Z) w
  have m := A.live.primal.axes
  have L : v.reg 178=word b (SlotsInit.inv false r n) :=
    (fr _ (.inl (by unfold Trials.shield;simp))).trans lhs
  obtain ⟨t,Q,ht,fr',l⟩ := Clinic.fields_exec (present_mem m hv) H₀.S.lanes H₀.S.depth L
  have mem := ht.trans hv
  have lim := Z.limit
  have A' : Base P H hb perm u B π σ ρ t :=
    A.keep hL (low.trans ((Nat.le_add_right _ _).trans lim.le))
      (fun _ _ => congrFun mem _)
  have back := load_keep fr fr'
  have q := D.request A' Z R ceiling hL low fit mem
  have sl : t.reg 135=word b (Lane.planes r) := (fr' _ (by unfold Clinic.stay;decide)).trans H₀.S.planes
  have e : Clinic.Entry t lo r n (Cuts.total r) (P.cell n+5)
      ((VBank.Z P r n H perm).data false).map ((VBank.Z P r n H perm).data true).map
      (SlotsInit.index true r n) (ReverseMirror.Place.map P n) (SlotsInit.inv false r n) := by
    refine ⟨l.rank,l.width,l.mask,l.left,l.right,l.row,?_,?_,?_,?_,sl⟩
    · exact (back _ (.inl (by unfold Trials.shield;simp))).trans lhs
    · exact (back _ (.inl (by unfold Trials.shield;simp))).trans rhs
    · exact (back _ (by unfold WMI.Search.Build.Rebase.DynamicLayout.Keep;simp)).trans D.args.base
    · exact (back _ (by unfold WMI.Search.Build.Rebase.DynamicLayout.Keep;simp)).trans D.total
  refine ⟨t,.seq F Q,⟨q,e,l,copied D.cuts (fun _ _ => congrFun mem _),D.breaks,D.coverage,?_,
    ?_,?_,?_,?_,sl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,Z.height,Z.size,?_,Z.shape.1⟩,mem,back⟩
  · rw [D.breaks.length,Z.height];rfl
  · rw [idx];exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.start
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.step
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.S.height
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.S.total
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.S.bits
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.S.lanes
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.S.depth
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.slab
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.span
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.S.dyad
  · exact (back _ (by unfold WMI.Search.Build.Rebase.DynamicLayout.Keep;simp)).trans D.args.head
  · exact (back _ (by unfold WMI.Search.Build.Rebase.DynamicLayout.Keep;simp)).trans D.args.step
  · exact (back _ (by unfold WMI.Search.Build.Rebase.DynamicLayout.Keep;simp)).trans D.keyLoc
  · exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.G.dist
  · rw [idx];exact (fr' _ (by unfold Clinic.stay;decide)).trans H₀.G.lo

  · refine ⟨pts,?_,D.modes.coverage,D.modes.tags,D.modes.small,D.modes.ranks,D.modes.modes⟩
    intro x hx
    obtain ⟨j,lt,hj,best,out⟩ := D.modes.written x hx
    refine ⟨j,lt,hj,best,?_⟩
    unfold ModeRAM.Out at *
    rw [mem]
    exact out

end WMI.PivotCache.Rebase.Register.Preflight
