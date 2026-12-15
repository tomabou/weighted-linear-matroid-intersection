import WMI.SearchClinicMiddle
import WMI.SearchClinicActive
import WMI.GXPreflightSupplier

/-! # Full physical predicate after the classifier and panel installation -/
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


structure Kit (enc : K ≃ Fin q) (mul : Cmd) (g e exp cw r n b : ℕ) (time δ : ℝ) : Prop where
  mat : BandTwin.MatRun enc mul e exp cw time δ
  sizes : PanelLease.Sizes b q (cols r n+b) g
  small : PanelLease.Sizes b q (cols r n+b) e
  space : (cols r n+b+2)^e≤PanelLease.slab (cols r n+b) g
  text : (Numeric.product false enc mul).span<2^b
  nativeWidth : wordBits cw (cols r n+b)≤b
  big : 30<2^b

theorem ready_roster
    (pr : Primed P H g perm A Bk π σ ρ s G a cs)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (lanes : planes r+1≤b) (high : a+count r (cols r n) b<2^b)
    (hb : 2^H≤b) (time δ : ℝ) (hr : 0<r) (hn : r≤n)
    (size : Sized G U d) (root : d=a+count r (cols r n) b+Rebase.DynamicLayout.dist r)
    (stepSize : G.step=Rebase.DynamicLayout.step r (cols r n) b (cols r n+b) g) :
    ∃ t k, Exec (middle q (enc 0).val) s k t ∧ k≤pay r n ∧
      Zone Trials.shield (beginSlots a r n) (a+count r (cols r n) b) s t ∧
      (∀ i, carriedPanel i → stable i → t.reg i=s.reg i) ∧
      ∀ v : State b, (∀ z : Word b, z.val<a+count r (cols r n) b → v.mem z=t.mem z) →
        View A π (VBank.Z P r n H perm) ρ Bk v a (P.cell n+5)
          (ReverseMirror.Place.map P n) (Cuts.total r) G.cut ∧
        Complete P Bk perm π ρ X hb g a G d time δ v := by
  have hs : Nav.Sweep.Start G s d := ⟨by rw [root];exact pr.start,by rw [stepSize];exact pr.step,
    by rw [pr.order];exact pr.total⟩
  have guide : Guide s a r n H g :=
    ⟨pr.bits,pr.lanes,pr.depth,pr.slab,pr.span,pr.dyad,pr.head,pr.stride⟩
  exact execute_middle pr.request pr.ports pr.values guide T pr.order pr.request.input.inc
    lanes high hb time δ hr hn size hs

theorem assembled
    (kit : Kit enc mul g e exp cw r n b time δ)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (pr : let D := layoutFor enc X hb Bk g base keys time δ
      Primed P H g perm A Bk π σ ρ s (D.mobile base cap) (base+D.stride*cap) cs)
    (existing : Base P H hb perm A Bk π σ ρ s)
    (lane : 2^H≤n+2) (capsOK : ∀ side, caps side≤cols r n)
    (capacity : let D := layoutFor enc X hb Bk g base keys time δ
      let G := D.mobile base cap
      Sized G (mass r (cols r n)) (D.start base cap) ∧ G.out (D.start base cap)≤(cols r n+b+2)^exp)
    (image : let D := layoutFor enc X hb Bk g base keys time δ
      let G := D.mobile base cap
      let a := base+D.stride*cap
      View A π (VBank.Z P r n H perm) ρ Bk v a (P.cell n+5)
        (ReverseMirror.Place.map P n) (Cuts.total r) G.cut ∧
      Complete P Bk perm π ρ X hb g a G (D.start base cap) time δ v)
    (low : let D := layoutFor enc X hb Bk g base keys time δ
      ∀ z : Word b, z.val<beginSlots (base+D.stride*cap) r n → v.mem z=s.mem z)
    (keep : ∀ i, Trials.shield i → v.reg i=s.reg i) :
    let D := layoutFor enc X hb Bk g base keys time δ
    ActivePanels P A π ρ Bk (VBank.Z P r n H perm) v (D.mobile base cap) mul mul caps
      H (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n)
        (mass r (cols r n)) (D.start base cap) := by
  intro D
  let a := base+D.stride*cap
  have pr' : Primed P H g perm A Bk π σ ρ s (D.mobile base cap) a cs := pr
  have pos : P.cell n+5+(n+r+r)≤beginSlots a r n := pr'.request.room.mask
  have upper : beginSlots a r n≤head a r n := by unfold beginSlots off head;omega
  have limit : head a r n<2^b := pr'.request.fit
  have held := existing.keep (t:=v) lane (by omega) (fun z hz => low _ (hz.trans_le pos))
  have floor : P.cell n≤D.start base cap :=
    le_trans (show P.cell n≤head a r n by omega) (prefix_fit (cap:=cap) (enc:=enc)
      (X:=X) (hb:=hb) (Bk:=Bk) (g:=g) (keys:=keys) (time:=time) (η:=δ) D rfl)
  exact active_panels (cap:=cap) (base:=base) (keys:=keys)
    held.live existing.aligned lane kit.mat kit.sizes kit.small kit.space kit.text
    kit.nativeWidth kit.big capsOK le_rfl image.1 T.1 T.2
    ((keep _ (by unfold Trials.shield;decide)).trans pr'.ports.inverse)
    ((keep _ (by unfold Trials.shield;decide)).trans pr'.ports.right)
    floor capacity image.2

end
end WMI.Search.Build.Band.Clinic
