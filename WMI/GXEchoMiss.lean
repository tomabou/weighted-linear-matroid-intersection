import WMI.GXEchoLap


/-! # Compact miss branch and bounded reordering lease -/
namespace WMI.PivotCache.Rebase.Register.Generic.Echo
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.Search.Cut
variable {ℓ N : ℕ} {reorder : Cmd} {Γ K A : ℝ} {hb₀ : 2^0≤b}
set_option maxHeartbeats 2600000



private theorem same {c : Cmd} {k l : ℕ} (p : Exec c s k t) (q : Exec c s l v) : t=v := by
  induction p generalizing l v with
  | skip => cases q; rfl
  | op => cases q; rfl
  | seq _ _ ih₁ ih₂ =>
    cases q with
    | seq a b =>
      obtain rfl := ih₁ a
      exact ih₂ b
  | yes nz _ ih =>
    cases q with
    | yes _ a => exact ih a
    | no z _ => contradiction
  | no z _ ih =>
    cases q with
    | yes _ _ => contradiction
    | no _ a => exact ih a
  | stop z =>
    cases q with
    | stop _ => rfl
    | more _ _ _ => contradiction
  | more nz _ _ ih₁ ih₂ =>
    cases q with
    | stop _ => contradiction
    | more _ a b =>
      obtain rfl := ih₁ a
      exact ih₂ b

private theorem swap {y j : ℕ} (init : Exec (.seq (capsule P probe) Parser.command) s k v)
    (nz : v.reg 170 ≠ word b 0) (ex : Exec (Generic.lap P probe reorder y j) s a t) :
    Exec (lap P probe reorder y j) s a t := by
  unfold Generic.lap VBank.period at ex
  cases ex with
  | seq ph branch =>
    cases ph with
    | seq pref select =>
      have eq := same init pref
      cases eq
      cases select with
      | no z _ => contradiction
      | yes h w => exact .seq (.seq pref (.yes h w)) branch

variable [DecidableEq E] [DecidableEq F] [Fintype E]
  {G : Shift r n → Twin.Book F r n → State b → Prop}

/-- The mirrored queue is a success-only action. A real exhausted
parse is evidence that the old Step's selector may be dropped. -/
theorem onMiss (U : Page P 0 hb₀ π σ perm ℓ y j f u B s)
    (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n 0 perm) 0)
    (fits : P.Fits n b)
    (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (width : ptr (P.tier (q+25)) n < 2^b)
    (text : (period P probe).span<2^b)
    (weights : ∀ i, (c.w i).natAbs ≤ First.top r N d)
    (step : u.Restart z cap es) (paid : TraceCost D y j Γ K)
    (order : Arrange P hb₀ π σ perm z B.clear reorder A G)
    (hold : ∀ {ord T w v}, G ord T w →
      (∀ a : Word b, a.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤a.val → v.mem a=w.mem a) → G ord T v) :
    ∃ ord T v a, Exec (lap P probe reorder y j) s a v ∧
      Page P 0 hb₀ π σ ord ℓ y j (fun _ => false) z T v ∧ Fence P n r s v ∧
      G ord T v ∧ liveCount T false=0 ∧ (v.reg 141).val=0 ∧
      ((a+2:ℕ):ℝ) ≤ ScaleLoop.tariff (n+r) Γ K u s + reload P r n b y j A := by

  obtain ⟨w,k,prepare,_,_,_,inp,_⟩ :=
    TwinDual.Generic.prepared U.live.axes U.aligned D S U.mark step.1
  obtain ⟨_,v,l,parse,_,_,flag,_⟩ := step.machine U.live.axes.room.old.pos D.cur inp
  have nz : v.reg 170 ≠ word b 0 := by
    rw [flag]
    have := inp.width
    exact wNonzero (by omega) (by decide)
  have prior : (VBank.period P probe).span<2^b := by
    simp only [period,VBank.period,VBank.play,ReverseMirror.Place.play,
      ReverseMirror.Place.step,Cmd.span] at text ⊢
    omega
  obtain ⟨ord,T,t,a,ex,endpoints⟩ :=
    Generic.onMiss U D S fits R L width prior weights step paid order hold
  exact ⟨ord,T,t,a,swap (.seq prepare parse) nz ex,endpoints⟩
end WMI.PivotCache.Rebase.Register.Generic.Echo
