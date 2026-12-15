import WMI.SearchPriceAmbientWork
import WMI.SearchBandEndpoints

/-! The pricing offsets are the complement of the actual first-slot
boundaries written by native seeks. This measures physical windows,
including holes. It does not charge by active-label cardinality. -/
namespace WMI.Search.Build
open WMI.RAM WMI.Contract WMI.Cost WMI.Search WMI.Search.Cut WMI.Search.Dual
open WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.Packed WMI.Packed.Tile WMI.Search.Build.Rebase
noncomputable section
variable {r n N b H h q Q g g' U a pc : ℕ} {η time : ℝ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable {s : State b} {G : Grid b} {ds : List ℕ} {D : Map b} {top : ℕ}

theorem Breaks.monotone (B : Breaks G ds top) : Monotone G.cut := by
  intro i j hj
  by_cases hi : j≤2^G.height
  · exact B.increasing i j hj hi
  · have E : G.cut j=top := by
      rw [B.index]
      simp only [List.getElem?_eq_none (show ds.length≤j by rw [B.length];omega),Option.getD_none]
    rw [E]
    by_cases lo : i≤2^G.height
    · exact (B.increasing i _ lo le_rfl).trans_eq B.exclusive
    · have low : ds.length ≤ i := by rw [B.length];omega
      rw [B.index]
      change ds[i]?.getD top≤top
      rw [List.getElem?_eq_none low]
      exact le_rfl

namespace Band

def chargedPosition (A : Priority.Stage c F₀ F₁) (w : Bool → ℕ) (pos : Bool → Node → ℕ)
    (i : Bool) (cut : ℕ) :=
  w i-first A i (w i) (pos i) cut

theorem chargedPosition_mono (w : Bool → ℕ) (pos : Bool → Node → ℕ) (i : Bool) :
    Monotone (chargedPosition A w pos i) := by
  intro lo hi h
  have P := first_anti A i (w i) (pos i) h
  unfold chargedPosition
  omega

theorem chargedPosition_sub (w : Bool → ℕ) (pos : Bool → Node → ℕ) (i : Bool) (lo hi : ℕ) :
    chargedPosition A w pos i hi-chargedPosition A w pos i lo=
      first A i (w i) (pos i) lo-first A i (w i) (pos i) hi := by
  have L := first_le (A:=A) (side:=i) (w:=w i) (pos:=pos i) (k:=lo)
  have R := first_le (A:=A) (side:=i) (w:=w i) (pos:=pos i) (k:=hi)
  unfold chargedPosition
  omega

theorem chargedPosition_capacity (w : Bool → ℕ) (pos : Bool → Node → ℕ) (i : Bool) (lo hi : ℕ) :
    chargedPosition A w pos i hi-chargedPosition A w pos i lo≤w i := by
  rw [chargedPosition_sub]
  exact (Nat.sub_le _ _).trans first_le

end Band

namespace TrialRate
open WMI.PivotCache WMI.PivotCache.Rebase.Register
variable {enc : K ≃ Fin q} {P : Twin.Engines enc η g g'}
variable {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {θ : Equiv.Perm (Fin r)}
variable {B : Twin.Book K r n} {Z : TwinDual.Layout r n} {left right : Cmd}
variable {w hist : Bool → ℕ} {pos : Bool → Node → ℕ}
variable {lo base u bb : ℕ}

theorem geometry_history (hh : H=depth r N Q) (hr : 0<r) (hN : r≤N) (hn : N≤n)
    (mode : Full.Mode N r Q) (hp : 0<h) (hc : h≤r)
    (inner : ∀ i, hist i≤blockSize r) :
    ∀ i, CrossingBill.Geometry r n h (2^H) (hist i) := by
  intro i
  exact cross_geometry hh hr hN hn mode hp hc
    ((show (hist i:ℝ)≤blockSize r by exact_mod_cast inner i).trans (blockSize_bounds hr).2)

theorem geometry_compact (hr : 0<r) (hn : r≤n) (hp : 0<h) (hc : h≤r)
    (inner : ∀ i, hist i≤blockSize r) :
    ∀ i, CrossingBill.Geometry r n h 1 (hist i) := by
  intro i
  have B := Real.one_le_sqrt.mpr (show (1:ℝ)≤r by exact_mod_cast hr)
  exact ⟨hr,hn,hp,hc,by decide,by norm_num;linarith only [B],
    (show (hist i:ℝ)≤blockSize r by exact_mod_cast inner i).trans (blockSize_bounds hr).2,.inl rfl⟩

theorem MobileLedger.of_plan
    (live : ResidentPlan P A π θ B Z s (D.mobile base h) left right
      (normal r A.q.labels.length h) H u bb U (D.start base h) pc)
    (height : (D.mobile base h).height=Cuts.height r)
    (size : ∀ (i : Bool), w i ≤ (if i then r else A.q.labels.length+2*r))
    (geometry : ∀ i, CrossingBill.Geometry r A.q.labels.length h (2^H) (hist i))
    (tariff : ∀ d<(D.mobile base h).height,
      ∀ x∈callsAt (normal r A.q.labels.length h) ((D.mobile base h).tree (D.start base h))
        (Nested.full A.q.graph) (Nested.roots (A.q.active lo)) d,
        ∀ i, PanelTariff q b H (hist i)
          (Band.first A i (w i) (pos i) x.low-Band.first A i (w i) (pos i) x.graph.cut)
          (Cross.filterShift b) (Lane.planes r) i (if i then x.panel.snd else x.panel.fst) time η) :
    Nonempty (MobileLedger A D enc left right lo base h H time η) := by
  obtain ⟨ds,pts,br,all,data⟩ := live.static
  have root := supply_valid A lo live.ceiling live.initial live.adequate
  have track := track_root A.q.graph (D.mobile base h).height root.roots root.high root.size
  refine ⟨⟨Band.chargedPosition A w pos,U,hist,br.monotone,
    Band.chargedPosition_mono w pos,live.initial,(A.q.active_bound lo).trans (Nat.sub_le _ _),height,?_,
    fun i => (Band.chargedPosition_capacity w pos i ..).trans (size i),geometry,?_⟩⟩
  · simpa only [Nat.zero_add] using track
  · intro d hd x hx i
    change PanelTariff q b H (hist i)
      (Band.chargedPosition A w pos i x.graph.cut-Band.chargedPosition A w pos i x.low)
      (Cross.filterShift b) (Lane.planes r) i (if i then x.panel.snd else x.panel.fst) time η
    rw [Band.chargedPosition_sub]
    exact tariff d hd x hx i

end TrialRate
end
end WMI.Search.Build
