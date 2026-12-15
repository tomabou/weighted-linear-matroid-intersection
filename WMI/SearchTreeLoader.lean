import WMI.SearchTreeAllocation
import WMI.SearchNumericFlexibleInstall

/-!
# Binding the twin numerical kernels to the recursive branch

Only polynomial placement, the static ordered headers, and respective
tiled-product tariffs are required here. IDs are quantified over a
numeric interval, never guessed or supplied by the caller.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}
open WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache
variable {side : Bool} {C : Slots b} {B : Panel b} {M : Gather.Meta}
variable {vs : Seen} {enc : K ≃ Fin q} {rows : Node → ℕ} {out : ℕ}
open WMI.PivotCache.Seed WMI.Search.Gather WMI.Search.Gather.Numeric
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
variable {γ γ' H ub bb addr before amount : ℕ} {η : ℝ} {P : Twin.Engines enc η γ γ'}
variable {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {hb : 2^H≤b}
variable {T : Site} {inner : Cmd}

theorem within (aligned : Twin.Aligned π σ τ book A) (Z : TwinDual.Layout r n)
    (work : Work (supply A) caps U ys) (side : Bool) :
    ∀ j<(Dual.inputs side ys).length,
       rowID (Numeric.rows book Z side) (Dual.inputs side ys) j<degree r n side := by
  intro j hj
  rw [rowID,dite_eq_left hj]
  exact Numeric.bound Z aligned (work.callers side _ (List.getElem_mem hj))

structure Primary (P : Twin.Engines enc η γ γ') (inner : Cmd) (A : Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (book : Twin.Book K r n) (Z : TwinDual.Layout r n)
    (s : State b) (B : Panel b) (caps : Budget) (l k H addr h lo d : ℕ) : Prop where
  layout : ∃ (M : Gather.Meta) (T : Site) (before amount : ℕ),
    Allocation A enc M B false l k T.out addr h d n (caps false) ∧
    Descriptor enc A π book Z s γ γ' H M T B false addr h before amount ∧
    lo≤M.line ∧
    ∀ (v z : ℕ) (ids : ℕ → ℕ), z≤caps false → (∀ i<z, ids i<r) →
    ∃ fee, Flexible.Resources enc false inner s (location Z T q B.slots.L γ γ' before false)
      M h B.flags fee z (book.cache false).history.length B.slots.k B.slots.L
      amount (cols r n) ids ∧ 21*v+24+fee+lateCost B z ≤ B.loadCost v z

structure Secondary (P : Twin.Engines enc η γ γ') (inner : Cmd) (A : Priority.Stage c F₀ F₁)
    (ρ : Equiv.Perm (Fin r)) (book : Twin.Book K r n) (Z : TwinDual.Layout r n)
    (s : State b) (B : Panel b) (caps : Budget) (l k H addr h lo d ub bb : ℕ) : Prop where
  layout : ∃ (M : Gather.Meta) (T : Site) (before amount : ℕ),
    Allocation A enc M B true l k T.out addr h d n (caps true) ∧
    B.slots.L=2^H ∧
    Tall.Fixed.Order A ρ B.slots (before*B.slots.L+T.off) amount ∧
    before*B.slots.L+T.off+amount≤r ∧
    Deck s true addr (book.cache true).history.length B.slots.L amount
      (Tall.Fixed.site T ub bb (TwinDual.VBank.addr P n true) q r H before) ∧
    Stripe.Static A M B s true false addr (pointer Z true) h (Numeric.rows book Z true) ∧
    lo≤M.line ∧
    ∀ (v z : ℕ) (ids : ℕ → ℕ), z≤caps true → (∀ i<z, ids i<cols r n) →
    ∃ fee, Tall.Budget inner enc s
      (Tall.Fixed.site T ub bb (TwinDual.VBank.addr P n true) q r H before)
      M h B.flags fee z (book.cache true).history.length B.slots.k amount H ids ∧
      21*v+24+fee+lateCost B z ≤ B.loadCost v z

structure Frame (P : Twin.Engines enc η γ γ') (A : Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (ρ : Equiv.Perm (Fin r))
    (book : Twin.Book K r n) (Z : TwinDual.Layout r n)
    (s : State b) (h H ub bb : ℕ) : Prop where
  info : ∃ (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) (hb : 2^H≤b)
      (σ : F₀ ≃ Fin (n+r)) (τ : F₁ ≃ Fin (n+r)),
    TwinDual.VBank.Live P book s H hb perm ∧
    Z=TwinDual.VBank.Z P r n H perm ∧
    Twin.Aligned π σ τ book A ∧ 2^H≤n+2 ∧ P.cell n≤h ∧
    Tall.Fixed.Picture enc (reverseCache book Z) ρ s ub bb h H hb

theorem primary_load (frame : Frame P A π ρ book Z s h H ub bb)
    (data : Primary P inner A π book Z s B caps l k H addr h lo d)
    (sl : Slice A.q.graph f l k) (work : Work (supply A) caps U ys)
    (bottom : h≤lo) (input : p+2*ys.length≤lo) (width : 20<2^b) :
    Dual.Load (Numeric.command false enc inner) Trials.shield s h B p addr lo d f false ys := by
  obtain ⟨_,hb,_,_,live,abi,aligned,_⟩ := frame.info
  obtain ⟨M,T,before,amount,space,inputData,leased,res⟩ := data.layout
  have base : TwinDual.Present P Z book s H hb := by rw [abi];exact live.axes
  obtain ⟨fee,call,pay⟩ := res ys.length _ _ (work.quota _) (within aligned Z work false)
  exact Flexible.install base aligned inputData (work.callers _) (allocated aligned sl space work)
    (gap_le space.gap (work.quota _)) call pay bottom leased input width

theorem secondary_load (frame : Frame P A π ρ book Z s h H ub bb)
    (data : Secondary P inner A ρ book Z s B caps l k H addr h lo d ub bb)
    (sl : Slice A.q.graph f l k) (work : Work (supply A) caps U ys)
    (bottom : h≤lo) (input : p+2*ys.length≤lo) (width : 20<2^b) :
    Dual.Load (Tall.probe enc inner) Trials.shield s h B p addr lo d f true ys := by
  obtain ⟨_,_,_,_,live,abi,aligned,sz,cell,pic⟩ := frame.info
  obtain ⟨M,T,before,amount,space,lane,order,bound,deck,prices,leased,res⟩ := data.layout
  obtain ⟨fee,call,pay⟩ := res ys.length _ _ (work.quota _) (within aligned Z work true)
  exact Tall.Fixed.install (U:=T) (before:=before) live abi aligned sz cell pic lane order
    bound deck prices (work.callers _) (allocated aligned sl space work)
    (gap_le space.gap (work.quota _)) call pay bottom leased input width

end WMI.Search.Build
