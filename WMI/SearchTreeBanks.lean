import WMI.SearchTreeLoader

/-! # Native endpoint of both physical cross calls -/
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

structure ActivePanels (P : Twin.Engines enc η γ γ') (A : Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (ρ : Equiv.Perm (Fin r))
    (book : Twin.Book K r n) (Z : TwinDual.Layout r n)
    (s : State b) (G : Grid b) (left right : Cmd) (caps : Budget)
    (H ub bb U d : ℕ) : Prop where
  frame : Frame P A π ρ book Z s d H ub bb
  width : 30<2^b
  seam : ∀ h j p, PlaceAt G d (h+1) j p →
    let A := G.twin (j+2^h)
    Lanes.Written s A.addr (A.header (outBase G p h)) ∧ A.addr+9≤d ∧
    leftBase G p h≤A.fst.mask ∧ A.cut≤A.snd.mask ∧
    leftBase G p h≤A.cut ∧ A.cut≤outBase G p h ∧
    2*(U+A.fst.slots.k*b+A.snd.slots.k*b)+G.offset≤G.step
  banks : ∀ h j p, PlaceAt G d (h+1) j p →
    let X := G.twin (j+2^h)
    Primary P left A π book Z s X.fst caps (G.cut j) (G.cut (j+2^h))
      H X.addr d (leftBase G p h) X.cut ∧
    Secondary P right A ρ book Z s X.snd caps (G.cut j) (G.cut (j+2^h))
      H X.addr d X.cut (outBase G p h) ub bb

theorem ActivePanels.panels
    (live : ActivePanels P A π ρ book Z s G left right caps H ub bb U d)
    (size : Sized G U d) : Panels G (supply A) A.q.graph s
      (Numeric.command false enc left) (Tall.probe enc right) caps U d := by
  refine ⟨live.width,live.seam,?_⟩
  intro h j p loc X f sl ys work
  have gp := size.gap
  have lo := loc.between.2.1
  have total := work.length
  have cover : leftBase G p h ≤ X.cut := (live.seam _ _ _ loc).2.2.2.2.1
  obtain ⟨lx,rx⟩ := live.banks _ _ _ loc
  have bd : 20<2^b := lt_trans (by decide) live.width
  have start : d≤leftBase G p h := by unfold leftBase;omega
  have gap : ioBase G p h+2*ys.length≤leftBase G p h := by unfold ioBase leftBase;omega
  exact ⟨primary_load live.frame lx sl work start gap bd,
    secondary_load live.frame rx sl work (start.trans cover) (gap.trans cover) bd⟩

end WMI.Search.Build
