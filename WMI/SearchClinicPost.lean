import WMI.SearchClinicReady

/-! # A discharged resident invariant, including later cursor and slot rewrites -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}

variable {γ γ' io : ℕ} {η time : ℝ} {P : Twin.Engines enc η γ γ'}
variable {Bk : Twin.Book K r n} {perm : Bool → Equiv.Perm (Fin (cols r n))}
variable {hb : 2^H≤b}

open WMI.Search.Build.Rebase.DynamicLayout WMI.PivotCache.TwinDual
variable {E : Type} {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c E E}
variable [DecidableEq E] [DecidableEq K]
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)}
variable {ρ : Equiv.Perm (Fin r)} {X : BandTwin.Shape A n}
variable {G : Grid b} {lo hi : ℕ} {δ : ℝ} {keys : ℕ → ℕ}
noncomputable section

variable {U : ℕ} {cs : List ℕ}
set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

open WMI.PivotCache.Rebase.Register.Preflight WMI.Contract
variable {base cap e exp cw pc : ℕ} {mul : Cmd} {caps : Budget}

variable {arc z α : ℕ} {J : Trials.Job}


theorem post
    (kit : Kit enc mul g e exp cw r n b time δ)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (pr : let D := layoutFor enc X hb Bk g base keys time δ
      Primed P H g perm A Bk π σ ρ s (D.mobile base cap) (base+D.stride*cap) cs)
    (existing : Base P H hb perm A Bk π σ ρ s)
    (lane : 2^H≤n+2) (capsOK : ∀ side, caps side≤cols r n)
    (size : let D := layoutFor enc X hb Bk g base keys time δ
      let G := D.mobile base cap
      Sized G (mass r (cols r n)) (D.start base cap) ∧ G.out (D.start base cap)≤(cols r n+b+2)^exp)
    (zero : keys 0=0) (len : A.q.labels.length=n+r)
    (final : let D := layoutFor enc X hb Bk g base keys time δ
      let G := D.mobile base cap
      let a := base+D.stride*cap
      ∀ v : State b, (∀ z : Word b, z.val<D.pc base cap → v.mem z=t.mem z) →
        View A π (VBank.Z P r n H perm) ρ Bk v a (P.cell n+5)
        (ReverseMirror.Place.map P n) (Cuts.total r) G.cut ∧
        Complete P Bk perm π ρ X hb g a G (D.start base cap) time δ v)
    (lease : let D := layoutFor enc X hb Bk g base keys time δ
      Zone Trials.shield (beginSlots (base+D.stride*cap) r n) (D.pc base cap) s t)
    (late : let D := layoutFor enc X hb Bk g base keys time δ
      ∀ z : Word b, z.val<D.pc base cap → v.mem z=t.mem z)
    (keep : ∀ i, Trials.shield i → v.reg i=t.reg i) :
    let D := layoutFor enc X hb Bk g base keys time δ
    ResidentPlan P A π ρ Bk (VBank.Z P r n H perm) v (D.mobile base cap) mul mul caps
      H (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n)
      (mass r (cols r n)) (D.start base cap) (D.pc base cap) := by
  intro D
  let G := D.mobile base cap
  let a := base+D.stride*cap
  let d := D.start base cap
  let pc := D.pc base cap
  have pr' : Primed P H g perm A Bk π σ ρ s G a cs := pr
  have br := pr'.breaks
  have bounds : beginSlots a r n≤pc ∧ pc≤d := by
    change beginSlots a r n≤a+count r (cols r n) b ∧
      a+count r (cols r n) b≤a+count r (cols r n) b+Rebase.DynamicLayout.dist r
    unfold beginSlots off count headerDelta;omega
  obtain ⟨pts,modes⟩ := pr'.mode
  have top : 2*A.q.top+1<G.cut (2^G.height) := by rw [br.exclusive];omega
  have gaps : Sized G (mass r (cols r n)) d := size.1
  have total : (32*(A.q.labels.length+r)+1)*2^G.height≤mass r (cols r n) := by
    rw [len,show n+r+r=cols r n from (by unfold WMI.PivotCache.Seed.cols;omega)]
    exact le_rfl
  have br' : Breaks G cs (G.cut (2^G.height)) := by rw [br.exclusive];exact br
  refine ⟨gaps.gap,gaps.spanFit,total,zero,top,gaps.small,cs,Seek.trimmed G pts,br',pr'.scarce,?_⟩
  intro z fr
  have seen (x : Word b) (hx : x.val<pc) : z.mem x=t.mem x :=
    (fr.mem x (.inl hx)).trans (late x hx)
  have low (x : Word b) (hx : x.val<beginSlots a r n) : z.mem x=s.mem x :=
    (seen x (hx.trans_le bounds.1)).trans (lease.mem x (.inl hx))
  have pins (i : Reg) (hi : Trials.shield i) : z.reg i=s.reg i := by
    have gt : 92 ≤ i.val := by rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (fr.keep i gt hi).trans ((keep i hi).trans (lease.keep i gt hi))
  have old : beginSlots a r n≤2^b := by
    have ok : head a r n<2^b := pr'.request.fit
    unfold head at ok;unfold beginSlots off;omega
  exact ⟨Seek.transfer modes old (bounds.1.trans bounds.2) low,
    assembled (base:=base) (keys:=keys) (cap:=cap) kit T pr existing lane
      capsOK size (final _ seen) low pins⟩

end
end WMI.Search.Build.Band.Clinic
