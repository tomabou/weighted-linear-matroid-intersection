import WMI.SearchPriceOverhead

/-! Non-stream part of the exact bus tariff. It is a natural-valued
pointwise receipt suitable for the top-level routing ledger, with
an independently checked sum over actual calls. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.Packed WMI.Packed.Tile Finset WMI.RAM
noncomputable section
variable {r n b h H q : ℕ} {η : ℝ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

def residualSide (q b shift prices H : ℕ) (hist : Bool → ℕ) (pos : Bool → ℕ → ℕ)
    (time η : ℝ) (side : Bool) (x : Call (Twin b)) : ℕ :=
  CrossingBill.fee side q b shift prices (x.rows side) (hist side) (CallSize (pos side) x) H+
    ⌈time*(1+numeric side (CallSize (pos side)) (2^H) (hist side) η x)⌉₊

def residualBill (q b shift prices H : ℕ) (hist : Bool → ℕ) (pos : Bool → ℕ → ℕ)
    (time η : ℝ) (x : Call (Twin b)) : ℕ :=
  residualSide q b shift prices H hist pos time η false x+
    residualSide q b shift prices H hist pos time η true x

theorem residual_cell {pos : Bool→ℕ→ℕ} {hist : Bool→ℕ}
    (x : Call (Twin b)) (shift prices : ℕ) {time : ℝ}
    (left right : Cmd) (shield : Reg → Prop)
    (tariff : ∀ side, PanelTariff q b H (hist side) (CallSize (pos side) x) shift prices side
        (if side then x.panel.snd else x.panel.fst) time η) :
    (Dual.bus b left right shield).fee x.panel x.stream≤
      66*x.stream.length+residualBill q b shift prices H hist pos time η x := by
  have L := panel_bill x.panel.fst x.stream (tariff false)
  have R := panel_bill x.panel.snd x.stream (tariff true)
  unfold residualBill residualSide
  simp only [Dual.bus,Dual.Twin.time,numeric,Call.rows,Bool.false_eq_true,ite_false,ite_true] at L R ⊢
  omega

private theorem list_sum {α : Type} (ys : List α) (f : α → ℕ) :
    (∑ i : Fin ys.length, f ys[i.val])=(ys.map f).sum := by
  rw [←coord_sum,Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [coord,Finset.mem_range.mp hi]

theorem residual_layer (G : Grid b) (mono : Monotone G.cut)
    (pos : Bool → ℕ → ℕ) (pm : ∀ i, Monotone (pos i))
    (f : Frozen) (xs : List Token) (t j p depth U : ℕ) (cut : f.cut=G.cut j)
    (pass : Track A.q.graph f (supply A) (G.cut (j+2^t)) t U xs)
    (span : ∀ side, pos side (G.cut (j+2^t))-pos side (G.cut j) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (height : depth≤Cuts.height r)
    (hist : Bool → ℕ) (X : ∀ side, CrossingBill.Geometry r n h (2^H) (hist side))
    (hη : 0≤η) (shift prices : ℕ) {time : ℝ} (htime : 0≤time) :
    let ys := callsAt (normal r n h) (plan G t j p) f xs depth
    (((ys.map (residualBill q b shift prices H hist pos time η)).sum:ℕ):ℝ)≤
      (2*CrossingBill.coefficient q b shift prices H+
        (32+time*(32+168*(r:ℝ)^η)))*CrossingBill.norm r n h (2^H) := by
  intro ys
  let N (side : Bool) (i : Fin ys.length) := numeric side (CallSize (pos side)) (2^H) (hist side) η ys[i.val]
  let W (side : Bool) (i : Fin ys.length) :=
    (CrossingBill.fee side q b shift prices (ys[i.val].rows side) (hist side) (CallSize (pos side) ys[i.val]) H:ℝ)
  have nc (side : Bool) : (∑ i, N side i)≤84*(r:ℝ)^η*CrossingBill.norm r n h (2^H) := by
    have F := numerical_layer_tiled (A:=A) (h:=h) (L:=2^H) (k:=hist side) (η:=η) G mono
      (pos side) (pm side) side f xs t j p depth U cut pass (span side) actual (X side).rank
      (X side).length (X side).cut (X side).cutoff hη (X side).lanes (X side).laneBound
      (X side).inner (X side).aspect
    dsimp at F
    unfold N CrossingBill.norm
    convert F using 1; ring
  have wc (side : Bool) : (∑ i, W side i)≤
      CrossingBill.coefficient q b shift prices H*CrossingBill.norm r n h (2^H) :=
    crossing_layer_overhead (A:=A) G mono (pos side) (pm side) side f xs t j p depth U cut pass
      (span side) actual height (X side) shift prices
  have m : (ys.length:ℝ)≤16*CrossingBill.norm r n h (2^H) := by
    have M := crossing_inventory (A:=A) (h:=h) (H:=H) G mono (pos false) (pm false) false
      f xs t j p depth U cut pass (span false) actual (X false).rank (X false).length height
    exact (M.sums (X false)).1
  have cell (i : Fin ys.length) (side : Bool) :
    (residualSide q b shift prices H hist pos time η side ys[i.val]:ℝ) ≤ W side i+time*(1+N side i)+1 := by
    have nzero : 0≤N side i := by
      unfold N numeric
      cases side <;> simp [work,WMI.Packed.Tile.rectangle] <;> positivity
    have up := (Nat.ceil_lt_add_one (mul_nonneg htime (add_nonneg (by norm_num : (0:ℝ)≤1) nzero))).le
    unfold residualSide
    push_cast
    change W side i+(⌈time*(1+N side i)⌉₊:ℝ)≤W side i+time*(1+N side i)+1
    linarith only [up]
  have both (i : Fin ys.length) :
      ((residualBill q b shift prices H hist pos time η ys[i.val]:ℕ):ℝ)≤
         W false i+W true i+time*(2+N false i+N true i)+2 := by
    unfold residualBill
    push_cast
    linarith only [cell i false,cell i true]
  rw [←list_sum]
  push_cast
  refine (sum_le_sum (fun i _=>both i)).trans ?_
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have qs := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right m (by norm_num : (0:ℝ)≤2)) (nc false)) (nc true)) htime
  linarith only [wc false,wc true,qs,m]

end
end WMI.Search.Build
