import WMI.GXPreflightLoad
import WMI.SearchDynamicEpilogue

/-! # The whole dual preflight, through both hardware prologues -/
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

def prime (P : Engines e η g h) (w : ℕ) := Cmd.seq (pre w) (.seq chamber (loader P w))
def cost (P : Engines e η g h) (w r n b : ℕ) :=
  (geoTicks r b w+3)+(bill r n b+((geoTicks r b w+3)+Clinic.fieldsFee P))

omit [DecidableEq E] [DecidableEq F] in
theorem early (pr : ∀ j, BeforeKeep j → t.reg j=s.reg j)
    (i : Reg) (hi : Trials.shield i ∨ i=90 ∨ i=91) : t.reg i=s.reg i := by
  apply pr
  unfold Trials.shield at hi
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;>
    unfold BeforeKeep WMI.Search.Build.Rebase.DynamicLayout.Keep Trials.shield <;> simp

theorem prime_exec (A : Base P H hb perm u B π σ ρ s)
    (M : Resident u B f π σ s) (R : Envelope lo r n b) (Z : Place G lo n r arc)
    (cut : G.cut=fun i => ((canonical u B f M.stored.labels)[i]?).getD (2*u.q.top+2))
    (hL : 2^H≤n+2) (low : P.cell n+5+(n+r+r)≤lo) (fit : Clinic.head lo r n<2^b)
    (hdr : Trials.Header s arc r (n+r) hh) (trial : s.reg 170=word b cap)
    (lhs : s.reg 178=word b (SlotsInit.inv false r n))
    (rhs : s.reg 179=word b ((VBank.Z P r n H perm).data true).map)
    (idx : lo=entry b r n arc w cap) :
    ∃ t k, Exec (prime P w) s k t ∧ k≤cost P w r n b ∧
      Primed P H w perm u B π σ ρ t G lo (canonical u B f M.stored.labels) ∧
      Zone Trials.shield lo (area lo r n) s t ∧ t.reg 90=s.reg 90 ∧ t.reg 91=s.reg 91 := by
  have ceiling := M.stored.ceiling R
  have fit₀ : P.cell n+5+(n+r+r)≤2^b := low.trans ((Nat.le_add_right _ _).trans Z.limit.le)
  obtain ⟨v,E,N,mem₀,pr⟩ := pre_exec (A.input hdr.ptr trial R Z) w
  have M' := M.keep (t:=v) R.room (fun _ _=>congrFun mem₀ _)
  have hd := hdr.same (early pr 165 (.inl (by unfold Trials.shield;simp))) mem₀
  have args : Args v lo (lo+headerDelta r (Seed.cols r n)) (headerStride r (Seed.cols r n) b) :=
    idx.symm ▸ (show Args v (entry b r n arc w cap)
      (entry b r n arc w cap+headerDelta r (Seed.cols r n)) (headerStride r (Seed.cols r n) b)
        from ⟨N.start,N.header,N.stride⟩)
  obtain ⟨a,k,pts,U,K,D,zone,a₀,a₁⟩ := total M' args R hd Z cut (le_refl _)
  have A' : Base P H hb perm u B π σ ρ a :=
    A.keep hL fit₀ (fun x hx=> (zone.mem x (.inl (hx.trans_le low))).trans (congrFun mem₀ x))
  have link (i : Reg) (hi : Trials.shield i) : a.reg i=s.reg i := by
    refine (zone.keep i ?_ hi).trans (early pr i (.inl hi))
    unfold Trials.shield at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨t,ld,Q,mem₁,post₀⟩ := load_exec A' D R Z ceiling hL low fit
    ((link _ (by unfold Trials.shield;simp)).trans hdr.ptr)
    ((link _ (by unfold Trials.shield;simp)).trans trial)
    ((link _ (by unfold Trials.shield;simp)).trans lhs)
    ((link _ (by unfold Trials.shield;simp)).trans rhs) idx
  refine ⟨t,_,.seq E (.seq U ld),Nat.add_le_add le_rfl (Nat.add_le_add K le_rfl),Q,
    ⟨fun x hx => (congrFun mem₁ x).trans ((zone.mem x hx).trans (congrFun mem₀ x)),
     fun i _ hi => (post₀ i (.inl hi)).trans (link i hi)⟩,?_,?_⟩
  · exact (post₀ _ (.inr (.inl rfl))).trans (a₀.trans (early pr _ (.inr (.inl rfl))))
  · exact (post₀ _ (.inr (.inr (.inl rfl)))).trans (a₁.trans (early pr _ (.inr (.inr rfl))))

omit [DecidableEq F] in
theorem Primed.anchor (W : Primed P H w perm u B π σ ρ s G lo cs)
    (idx : lo=entry b r n arc w cap) : Anchor s r n arc w cap := by
  subst lo
  exact ⟨W.start,W.step,W.total,W.span,W.dist,W.lo⟩

end WMI.PivotCache.Rebase.Register.Preflight
