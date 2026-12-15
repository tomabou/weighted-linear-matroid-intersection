import WMI.SearchPriceOverheadGeometry
import WMI.SearchPriceOverheadMath
import WMI.SearchPriceLayerSlots
import WMI.SearchCutoffPad
import WMI.SearchGatherLate

/-! Actual capped recursion incurs the footprint and step clocks of
its measured child lists, not those of an arbitrary rectangular
oracle. This is the level bound for the non-tensor part of the search. -/
namespace WMI.Search.Build.CrossingBill
open WMI.Packed WMI.Packed.Tile WMI.Search WMI.Search.Cross Finset
noncomputable section
variable {m r n h H k : ℕ} {side : Bool} {rows cols : Fin m → ℕ}

def coefficient (q b d p H : ℕ) : ℝ :=
  200*(numericalConstant q:ℝ)*(H+1)+50*(filterConstant p:ℝ)+
    76*(Cross.rate d+15:ℕ)*b/(2:ℝ)^H

theorem Inventory.fee_sum (G : Geometry r n h (2^H) k) (A : Inventory side r n h (2^H) rows cols) :
    (∑ i, (fee side q b d p (rows i) k (cols i) H:ℝ))≤
      coefficient q b d p H*norm r n h (2^H) := by
  let X := norm r n h (2^H)
  obtain ⟨z,_,_,_,nb',_,_⟩ := G.base_ratios
  obtain ⟨_,_,_,w,_,_⟩ := A.sums G
  have W : (∑ i, (Rows.parts (cols i) (2^H):ℝ))≤76*X/(2:ℝ)^H := by
    have w' : (∑ i, (Rows.parts (cols i) (2^H):ℝ))≤19*((n:ℝ)/(2:ℝ)^H) := by
      simpa only [mul_div_assoc,Nat.cast_pow,Nat.cast_ofNat] using w
    have f : (n:ℝ)/(2:ℝ)^H≤4*X/(2:ℝ)^H := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using nb'
    refine (w'.trans (mul_le_mul_of_nonneg_left f (by norm_num))).trans_eq ?_
    ring
  have M := A.basic_sum G
  let num (i : Fin m) := if side then rightArea (rows i) k (cols i) H else leftArea (rows i) k (Rows.parts (cols i) (2^H))
  have E : (∑ i, num i)≤200*(H+1)*X := by
    cases side
    · have le := A.left_sum G
      have h := le_mul_of_one_le_right z (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) H) : (1:ℝ)≤H+1)
      simpa only [num,Bool.false_eq_true,ite_false] using le.trans (by linarith only [h,z])
    · simpa only [num,ite_true] using A.right_sum G
  have V (i : Fin m) : (fee side q b d p (rows i) k (cols i) H:ℝ)≤
      (numericalConstant q:ℝ)*num i+(filterConstant p:ℝ)*basic (rows i) (Rows.parts (cols i) (2^H))+
        ((Cross.rate d+15:ℕ):ℝ)*b*(Rows.parts (cols i) (2^H)) := by
    cases side
    · exact left_fee q b d p (rows i) k (cols i) H
    · exact right_fee q b d p (rows i) k (cols i) H
  have J := sum_le_sum (fun i (_ : i∈(univ : Finset (Fin m))) => V i)
  simp only [sum_add_distrib,←mul_sum] at J
  refine J.trans ?_
  have s := add_le_add (add_le_add (mul_le_mul_of_nonneg_left E (by positivity : 0≤(numericalConstant q:ℝ)))
    (mul_le_mul_of_nonneg_left M (by positivity : 0≤(filterConstant p:ℝ))))
    (mul_le_mul_of_nonneg_left W (by positivity : 0≤((Cross.rate d+15:ℕ):ℝ)*b))
  unfold coefficient
  convert s using 1
  all_goals push_cast; ring

end
end WMI.Search.Build.CrossingBill

namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.Packed WMI.Packed.Tile Finset
open WMI.RAM
noncomputable section
variable {r n b h H k q : ℕ} {η : ℝ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

private theorem list_sum {α : Type} (ys : List α) (f : α → ℕ) :
    (∑ i : Fin ys.length, f ys[i.val])=(ys.map f).sum := by
  rw [←coord_sum,Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [coord,Finset.mem_range.mp hi]

theorem crossing_inventory (G : Grid b) (mono : Monotone G.cut)
    (pos : ℕ → ℕ) (pm : Monotone pos) (side : Bool)
    (f : Frozen) (xs : List Token) (t j p depth U : ℕ) (cut : f.cut=G.cut j)
    (pass : Track A.q.graph f (supply A) (G.cut (j+2^t)) t U xs)
    (span : pos (G.cut (j+2^t))-pos (G.cut j) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (hr : 0<r) (hn : r≤n)
    (height : depth≤Cuts.height r) :
    let ys := callsAt (normal r n h) (plan G t j p) f xs depth
    CrossingBill.Inventory side r n h (2^H)
      (fun i : Fin ys.length => (ys[i.val]).rows side)
      (fun i : Fin ys.length => CallSize pos ys[i.val]) := by
  intro ys
  have width : 2^depth≤4*r :=
    (Nat.pow_le_pow_right (by decide : 0<2) height).trans (Cuts.small hr)
  have count : ys.length≤4*r := (level_nodes G f xs _ t j p depth).trans width
  have rsum : (∑ i : Fin ys.length, (ys[i.val]).rows side)≤ if side then n else r := by
    rw [list_sum]
    exact (rows_level (i:=side) G mono (closed_supply A) t j p depth U xs _ cut pass).trans
      (band_supply side actual A.q.graph.rank _ _)
  have ysum : (∑ i : Fin ys.length, CallSize pos ys[i.val])≤ if side then r else 3*n := by
    rw [list_sum]
    refine ((level_spans G mono pos pm f xs _ t j p depth cut).trans span).trans ?_
    cases side
    · simp only [Bool.false_eq_true,ite_false];omega
    · simp
  have cap (i : Fin ys.length) : (ys[i.val]).rows side≤normal r n h side :=
    callsAt_row_cap _ _ _ _ _ _ (List.getElem_mem i.isLt) _
  have S := level_slots G f xs (normal r n h) t j p depth pos pm mono cut (Nat.two_pow_pos H)
  have ww : ((2:ℕ)^depth:ℝ)≤4*(r:ℝ) := by exact_mod_cast width
  have span' : ((pos (G.cut (j+2^t))-pos (G.cut j):ℕ):ℝ)≤ if side then (r:ℝ) else 3*(n:ℝ) := by
    cases side
    · have l : pos (G.cut (j+2^t))-pos (G.cut j)≤3*n := by simp at span;omega
      exact_mod_cast l
    · exact_mod_cast span
  exact ⟨count,rsum,ysum,cap,S.trans (add_le_add (div_le_div_of_nonneg_right span' (by positivity)) ww)⟩

theorem crossing_layer_overhead (G : Grid b) (mono : Monotone G.cut)
    (pos : ℕ → ℕ) (pm : Monotone pos) (side : Bool)
    (f : Frozen) (xs : List Token) (t j p depth U : ℕ) (cut : f.cut=G.cut j)
    (pass : Track A.q.graph f (supply A) (G.cut (j+2^t)) t U xs)
    (span : pos (G.cut (j+2^t))-pos (G.cut j) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (height : depth≤Cuts.height r)
    (X : CrossingBill.Geometry r n h (2^H) k) (d priceWidth : ℕ) :
    let ys := callsAt (normal r n h) (plan G t j p) f xs depth
    (∑ i : Fin ys.length, (CrossingBill.fee side q b d priceWidth (ys[i.val].rows side) k
        (CallSize pos ys[i.val]) H:ℝ))≤
      CrossingBill.coefficient q b d priceWidth H*CrossingBill.norm r n h (2^H) := by
  intro ys
  have I := crossing_inventory (A:=A) (h:=h) (H:=H) G mono pos pm side f xs t j p depth U cut
    pass span actual X.rank X.length height
  exact I.fee_sum X

/-- The exact static fee defined by each panel constructor. The right
matrix product is billed in source-lane layout. The assumption is
about that fixed fee definition, not about any execution's clock. -/
def PanelTariff (q b H hist y d prices : ℕ) (side : Bool)
    (B : Panel b) (time η : ℝ) : Prop :=
  B.planes=prices ∧ B.shift=d ∧ B.slots.k=Rows.parts y (2^H) ∧
    ∀ v a, B.loadCost v a ≤ 21*v+24+Gather.lateCost B a+
      CrossingBill.numerical side q a hist y H+
      ⌈time*(1+(if side then work y hist (Rows.parts a (2^H)) η
        else work a hist (Rows.parts y (2^H)) η))⌉₊

theorem panel_bill (B : Panel b) (ys : List Packet)
    {time : ℝ} {y d prices hist : ℕ} {side : Bool}
    (rate : PanelTariff q b H hist y d prices side B time η) :
    let a := (Dual.inputs side ys).length
    (Dual.time B side ys+Dual.mergeTime B side ys+26:ℕ) ≤
      21*ys.length+CrossingBill.fee side q b d prices a hist y H+
      ⌈time*(1+(if side then work y hist (Rows.parts a (2^H)) η
        else work a hist (Rows.parts y (2^H)) η))⌉₊ := by
  intro a
  have f := rate.2.2.2 ys.length a
  unfold Dual.time Dual.filterFee Dual.mergeTime CrossingBill.fee CrossingBill.otherCost
  unfold Gather.lateCost at f
  rw [rate.1,rate.2.2.1] at f
  rw [rate.1,rate.2.1,rate.2.2.1]
  dsimp only [a] at f ⊢
  omega

theorem panel_bill_real (B : Panel b) (ys : List Packet)
    {time : ℝ} (time_pos : 0≤time) {y d prices hist : ℕ} {side : Bool}
    (rate : PanelTariff q b H hist y d prices side B time η) :
    let a := (Dual.inputs side ys).length
    ((Dual.time B side ys+Dual.mergeTime B side ys+26:ℕ):ℝ) ≤
      21*(ys.length:ℝ)+CrossingBill.fee side q b d prices a hist y H+
      time*(1+(if side then work y hist (Rows.parts a (2^H)) η
        else work a hist (Rows.parts y (2^H)) η)) := by
  intro a
  let x := time*(1+(if side then work y hist (Rows.parts a (2^H)) η
        else work a hist (Rows.parts y (2^H)) η))
  have eq : 0≤x := by
    unfold x
    apply mul_nonneg time_pos
    apply add_nonneg (by norm_num)
    cases side <;> simp only [ite_true,Bool.false_eq_true,ite_false,work,WMI.Packed.Tile.rectangle] <;> positivity
  have C : (((⌈x⌉₊:ℕ):ℝ)) < x+1 := Nat.ceil_lt_add_one eq
  have N : 0<CrossingBill.fee side q b d prices a hist y H := by
    unfold CrossingBill.fee CrossingBill.otherCost
    omega
  have Bound : Dual.time B side ys+Dual.mergeTime B side ys+26 ≤
      21*ys.length+CrossingBill.fee side q b d prices a hist y H-1+⌈x⌉₊ := by
    have F := rate.2.2.2 ys.length a
    unfold Dual.time Dual.filterFee Dual.mergeTime CrossingBill.fee CrossingBill.otherCost
    unfold Gather.lateCost at F
    rw [rate.1,rate.2.2.1] at F
    rw [rate.1,rate.2.1,rate.2.2.1]
    unfold x
    dsimp only [a] at F ⊢
    omega
  have V : (↑(Dual.time B side ys+Dual.mergeTime B side ys+26):ℝ) ≤
      21*(ys.length:ℝ)+CrossingBill.fee side q b d prices a hist y H-1+⌈x⌉₊ := by
    have W : ((Dual.time B side ys+Dual.mergeTime B side ys+26:ℕ):ℝ) ≤
      ((21*ys.length+CrossingBill.fee side q b d prices a hist y H-1+⌈x⌉₊:ℕ):ℝ) := by exact_mod_cast Bound
    have zero : 1≤21*ys.length+CrossingBill.fee side q b d prices a hist y H := by omega
    push_cast [Nat.cast_sub zero] at W
    simpa only [Nat.cast_add,Nat.cast_ofNat] using W
  change _≤21*(ys.length:ℝ)+CrossingBill.fee side q b d prices a hist y H+x
  linarith only [C,V]


/-- Complete nonrecursive crossing tariff at one actual DFS level.
The 66 packet-stream instructions per input remain explicit for the
separate routing ledger. The only rank-dependent multiplication
charge is the previously proved tiled layer. -/
theorem crossing_layer_bill (G : Grid b) (mono : Monotone G.cut)
    (pos : Bool → ℕ → ℕ) (pm : ∀ i, Monotone (pos i))
    (f : Frozen) (xs : List Token) (t j p depth U : ℕ) (cut : f.cut=G.cut j)
    (pass : Track A.q.graph f (supply A) (G.cut (j+2^t)) t U xs)
    (span : ∀ side, pos side (G.cut (j+2^t))-pos side (G.cut j) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (height : depth≤Cuts.height r)
    (hist : Bool → ℕ) (X : ∀ side, CrossingBill.Geometry r n h (2^H) (hist side))
    (hη : 0≤η) (shift prices : ℕ) {time : ℝ} (htime : 0≤time)
    (left right : Cmd) (shield : Reg → Prop)
    (tariff : ∀ x∈callsAt (normal r n h) (plan G t j p) f xs depth, ∀ side,
      PanelTariff q b H (hist side) (CallSize (pos side) x) shift prices side
        (if side then x.panel.snd else x.panel.fst) time η) :
    let ys := callsAt (normal r n h) (plan G t j p) f xs depth
    (crosses (Dual.bus b left right shield) (normal r n h) (plan G t j p) f xs depth:ℝ)≤
      66*(∑ i : Fin ys.length, (ys[i.val].stream.length:ℝ))+
      (2*CrossingBill.coefficient q b shift prices H+
        time*(32+168*(r:ℝ)^η))*CrossingBill.norm r n h (2^H) := by
  intro ys
  let V (i : Fin ys.length) := (ys[i.val].stream.length:ℝ)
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
  have cell (i : Fin ys.length) :
      ((Dual.bus b left right shield).fee ys[i.val].panel ys[i.val].stream:ℝ) ≤
      66*V i+W false i+W true i+time*(2+N false i+N true i) := by
    have L := panel_bill_real (η:=η) ys[i.val].panel.fst ys[i.val].stream htime
      (tariff _ (List.getElem_mem i.isLt) false)
    have R := panel_bill_real (η:=η) ys[i.val].panel.snd ys[i.val].stream htime
      (tariff _ (List.getElem_mem i.isLt) true)
    simp only [Dual.bus,Dual.Twin.time]
    push_cast at L R ⊢
    unfold V W N numeric
    simp only [Bool.false_eq_true,ite_false,ite_true,Call.rows] at L R ⊢
    linarith only [L,R]
  have S : (crosses (Dual.bus b left right shield) (normal r n h) (plan G t j p) f xs depth:ℝ)=
      ∑ i : Fin ys.length, ((Dual.bus b left right shield).fee ys[i.val].panel ys[i.val].stream:ℝ) := by
    change (((ys.map (fun x => (Dual.bus b left right shield).fee x.panel x.stream)).sum:ℕ):ℝ)=_
    rw [←list_sum]
    push_cast
    rfl
  rw [S]
  refine (sum_le_sum (fun i _ => cell i)).trans ?_
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have qs := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right m (by norm_num : (0:ℝ)≤2)) (nc false)) (nc true)) htime
  linarith only [wc false,wc true,qs]

end
end WMI.Search.Build
