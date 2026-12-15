import WMI.SearchDynamicPlace

/-! Join the actual cap-local preprocessing chamber and the mutable
panel pass, both sharing one aperture. This differs from a disjoint
concatenation: an output written by the first phase may be read or
replaced by the second phase within that same lease. -/
namespace WMI.Search.Build.Rebase
open WMI.RAM WMI.Search WMI.Search.Cut WMI.Search.Trials WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.PivotCache WMI.PivotCache.Twin
open WMI.PivotCache.Seed WMI.Search.Gather
variable {b r n q γ γ' H ub bb U p base queue lo : ℕ}
variable {E K F₀ F₁ : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Priority.Stage c F₀ F₁}
variable {enc : K ≃ Fin q} {η : ℝ} {P : Engines enc η γ γ'}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {ρ : Equiv.Perm (Fin r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n}
variable {s : State b} {D : Map b} {left right chamber panels : Cmd}
variable {chamberFee panelsFee : ℕ→ℕ} {Ready : ℕ→State b→Prop}

theorem same_zone {t u : State b} {shield : Reg→Prop} {a k : ℕ}
    (A : Zone shield a k s t) (B : Zone shield a k t u) : Zone shield a k s u :=
  ⟨fun i hi => (B.mem i hi).trans (A.mem i hi),fun i hi ok => (B.keep i hi ok).trans (A.keep i hi ok)⟩

def fees (chamber panels : ℕ→ℕ) (h : ℕ) := chamber h+panels h

def Chamber (A : Priority.Stage c F₀ F₁) (D : Map b) (s : State b) (enc : K ≃ Fin q)
    (left right chamber : Cmd) (p base queue lo : ℕ) (chamberFee panelsFee : ℕ→ℕ)
    (Ready : ℕ→State b→Prop) : Prop :=
  let J := D.dynamic A lo p base queue enc left right (fees chamberFee panelsFee)
  ∀ origin : State b, Archive J origin p (A.q.active lo) →
    (∀ z : Word b, z.val < p ∨ J.base ≤ z.val → origin.mem z=s.mem z) →
    (∀ j : Reg, 92≤j.val → (j.val < 150 ∨ 161 < j.val) → origin.reg j=s.reg j) →
    ∀ h, 0 < h → h ≤ r → ∀ t : State b, Live J origin t h →
      t.reg 90=word b (normal r A.q.labels.length h false) →
      t.reg 91=word b (normal r A.q.labels.length h true) →
      ∃ v k, Exec chamber t k v ∧ k≤chamberFee h ∧
        Zone Trials.shield (J.beginAt h) (D.pc base h) t v ∧ Ready h v

def PanelPhase (P : Engines enc η γ γ') (A : Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (ρ : Equiv.Perm (Fin r)) (book : Twin.Book K r n)
    (Z : TwinDual.Layout r n) (D : Map b) (left right panels : Cmd)
    (H ub bb U p base queue lo : ℕ) (chamberFee panelsFee : ℕ→ℕ)
    (Ready : ℕ→State b→Prop) : Prop :=
  let J := D.dynamic A lo p base queue enc left right (fees chamberFee panelsFee)
  ∀ h, 0 < h → h ≤ r → ∀ t : State b, Ready h t →
    ∃ v k, Exec panels t k v ∧ k≤panelsFee h ∧
      Zone Trials.shield (J.beginAt h) (D.pc base h) t v ∧
      Source (D.mobile base h) v (D.start base h) (D.pc base h) ∧
      Initial v p (D.pc base h) (A.q.active lo) (normal r A.q.labels.length h) ∧
      ResidentPlan P A π ρ book Z v (D.mobile base h) left right
        (normal r A.q.labels.length h) H ub bb U (D.start base h) (D.pc base h)

theorem dynamic_chain (first : Chamber A D s enc left right chamber p base queue lo chamberFee panelsFee Ready)
    (last : PanelPhase P A π ρ book Z D left right panels H ub bb U p base queue lo chamberFee panelsFee Ready) :
    Dynamic P A π ρ book Z s D left right (.seq chamber panels) (fees chamberFee panelsFee)
      H ub bb U p base queue lo := by
  intro origin archive mem pins h pos cap t live L R
  obtain ⟨u,j,E,budget,F,ready⟩ := first origin archive mem pins h pos cap t live L R
  obtain ⟨v,k,C,ticks,W,source,initial,plan⟩ := last h pos cap u ready
  exact ⟨v,_,.seq E C,Nat.add_le_add budget ticks,same_zone F W,source,initial,plan⟩

end WMI.Search.Build.Rebase
