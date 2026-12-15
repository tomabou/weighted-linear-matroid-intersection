import WMI.SearchBandSeam
import WMI.SearchClinicStatic
import WMI.SearchTreeBanks
import WMI.SearchTreeMirror

/-! Turn the actual finite collection of Clinic descriptors into the
panels consumed by the recursive native search. The selected rows remain
fully quantified; only fixed physical metadata are resident. -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Search.Gather WMI.Search.Gather.Numeric WMI.GX.Net WMI.GX.Net.Lane
open WMI.PivotCache WMI.PivotCache.TwinDual WMI.PivotCache.Seed
open WMI.Search.Build.Rebase WMI.Search.Build.Rebase.DynamicLayout
open WMI.Search.Build.PanelLease
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {K E : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {r n b q H g e G₀ G₁ base cap count maskBase fwd cw exp U : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : GX.Scale D₀ D₁} {A : Priority.Stage c E E}
variable {enc : K≃Fin q} {α time η : ℝ} {P : Twin.Engines enc α G₀ G₁} {hb : 2^H≤b}
variable {Bk : Twin.Book K r n} {s : State b} {π : E ⊕ Fin r ≃ Fin (cols r n)}
variable {σ : E≃Fin (n+r)} {perm : Bool→Fin (cols r n)≃Fin (cols r n)} {ρ : Equiv.Perm (Fin r)}
variable {X : BandTwin.Shape A n} {caps : Budget} {keys : ℕ→ℕ} {inner : Cmd}

abbrev layoutFor (enc : K≃Fin q) (X : BandTwin.Shape A n) (hb : 2^H≤b)
    (Bk : Twin.Book K r n) (g base : ℕ) (keys : ℕ→ℕ) (time η : ℝ) :=
  BandTwin.layout X enc hb g base keys (fun side => (Bk.cache side).history.length) time η

omit [DecidableEq E] [DecidableEq K] in
theorem panel_frame
    (R : ReverseMirror.Place.Live P Bk s H hb perm ρ)
    (aligned : Twin.Aligned π σ σ Bk A) (lane : 2^H≤n+2) {d : ℕ} (lo : P.cell n≤d) :
    Build.Frame P A π ρ Bk (VBank.Z P r n H perm) s d H
      (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n) := Build.Frame.of_mirror R aligned lane lo

theorem prefix_fit (D : Map b)
    (eq : D=layoutFor enc X hb Bk g base keys time η) :
    head (base+D.stride*cap) r n≤D.start base cap := by
  subst D
  change head (base+(BandTwin.layout X enc hb g base keys
    (fun side => (Bk.cache side).history.length) time η).stride*cap) r n ≤
    base+(BandTwin.layout X enc hb g base keys
      (fun side => (Bk.cache side).history.length) time η).stride*cap+
      DynamicLayout.count r (cols r n) b+DynamicLayout.dist r
  unfold head DynamicLayout.count headerDelta
  omega

theorem local_caps (a : ℕ) :
    off a r n 103+cols r n≤head a r n ∧
    (∀ side, srcBase a r n side+Numeric.degree r n side*planes r≤head a r n) := by
  constructor
  · unfold off head
    omega
  · intro side
    cases side
    · rw [head_eq]
      change off a r n 110+r*planes r≤rightStart a r n+cols r n*planes r
      unfold rightStart
      omega
    · rw [head_eq]
      exact le_rfl

theorem active_panels
    (R : ReverseMirror.Place.Live P Bk s H hb perm ρ)
    (aligned : Twin.Aligned π σ σ Bk A) (lane : 2^H≤n+2)
    (M : BandTwin.MatRun enc inner e exp cw time η)
    (sizes : Sizes b q (cols r n+b) g) (small : Sizes b q (cols r n+b) e)
    (space : (cols r n+b+2)^e≤slab (cols r n+b) g)
    (text : (Numeric.product false enc inner).span<2^b)
    (nativeWidth : wordBits cw (cols r n+b)≤b) (big : 30<2^b)
    (capSmall : ∀ side, caps side≤cols r n) (massOk : U≤DynamicLayout.mass r (cols r n))
    (view : let D := layoutFor enc X hb Bk g base keys time η
      View A π (VBank.Z P r n H perm) ρ Bk s (base+D.stride*cap) maskBase fwd count keys)
    (x₀ : X.pos false=(Band.left A π (VBank.Z P r n H perm)).pos)
    (x₁ : X.pos true=(Band.right A ρ).pos)
    (p₀ : s.reg 178=word b (SlotsInit.inv false r n))
    (p₁ : s.reg 179=word b ((VBank.Z P r n H perm).data true).map)
    (allowed : let D := layoutFor enc X hb Bk g base keys time η
      P.cell n≤D.start base cap)
    (capacity : let D := layoutFor enc X hb Bk g base keys time η
      let G := D.mobile base cap
      Sized G U (D.start base cap) ∧ G.out (D.start base cap)≤(cols r n+b+2)^exp)
    (image : let D := layoutFor enc X hb Bk g base keys time η
      let G := D.mobile base cap
      ∀ h j p, PlaceAt G (D.start base cap) (h+1) j p →
        Footprint P Bk perm π ρ X hb g (base+D.stride*cap)
          (leftBase G p h) (BandTwin.addr r (cols r n) b base (D.stride*cap) (j+2^h))
          (G.cut j) (G.cut (j+2^h)) time η s) :
    let D := layoutFor enc X hb Bk g base keys time η
    ActivePanels P A π ρ Bk (VBank.Z P r n H perm) s (D.mobile base cap) inner inner caps
      H (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n) U (D.start base cap) := by
  intro D
  let G := D.mobile base cap
  let d := D.start base cap
  let a := base+D.stride*cap
  let C := cols r n
  let N := C+b
  let Z := VBank.Z P r n H perm
  let UB := ReverseMirror.Place.u P n
  let BB := ReverseMirror.Place.baseline P n
  have view' : View A π Z ρ Bk s a maskBase fwd count keys := view
  have prefixLo : head a r n≤d := prefix_fit (X:=X) (enc:=enc) (hb:=hb) (Bk:=Bk) (keys:=keys)
    (base:=base) (cap:=cap) (g:=g) (time:=time) (η:=η) D rfl
  obtain ⟨iotaEnd,source⟩ := local_caps (r:=r) (n:=n) a
  have mx := (Tall.axes_low R.primal lane (show P.cell n≤d from allowed)).1
  have pointL (j : E) :
      X.pos false (.target false (A.p.tag (.inl j)))=((Z.data false).perm.symm (π (.inl j))).val := by
    rw [x₀]
    exact Band.left_index A π Z j
  have pointR (j : Fin r) : X.pos true (.target true (A.p.tag (A.state.b₁ j)))=(ρ.symm j).val := by
    rw [x₁]
    exact Band.right_index A ρ j
  refine ⟨panel_frame R aligned lane allowed,big,?_,?_⟩
  · intro h j p loc T
    let l := BandTwin.addr r C b base (D.stride*cap) (j+2^h)
    let L := leftBase G p h
    let ext := PanelLease.extent N g
    have seam := BandTwin.layout_seam X enc hb keys (fun z => (Bk.cache z).history.length) time η loc massOk
    have data := (image h j p loc).1
    have E : T=⟨l,L+ext,field enc X false hb g L l (G.cut j) (G.cut (j+2^h))
      (Bk.cache false).history.length time η,
      field enc X true hb g L l (G.cut j) (G.cut (j+2^h)) (Bk.cache true).history.length time η⟩ := by
      simpa only [field,Suffix.pointer,labels,half,Bool.toNat_false,Bool.toNat_true,Nat.zero_mul,
        Nat.one_mul,Nat.add_zero,BandTwin.recOffset] using
        (BandTwin.layout_at X enc hb g base keys (fun z => (Bk.cache z).history.length) time η cap h j p loc)
    have O : outBase G p h=L+2*ext := by
      unfold outBase middle L leftBase
      rfl
    refine ⟨?_,seam.1,seam.2.1,seam.2.2.1,seam.2.2.2.1,seam.2.2.2.2.1,seam.2.2.2.2.2.1⟩
    rw [E,O]
    exact data
  · intro h j p loc T
    let l := BandTwin.addr r C b base (D.stride*cap) (j+2^h)
    let L := leftBase G p h
    let ext := PanelLease.extent N g
    let right := L+ext
    let B₀ := BandTwin.makePanel enc X false hb g L (l+105) (G.cut j) (G.cut (j+2^h))
      (Bk.cache false).history.length time η
    let B₁ := BandTwin.makePanel enc X true hb g right (l+105+BandTwin.recOffset r C b) (G.cut j) (G.cut (j+2^h))
      (Bk.cache true).history.length time η
    let iota := off a r n 103
    have floor : d≤L := by have H := loc.between.2.1;unfold L leftBase;omega
    have floorR : d≤right := by unfold right;omega
    have span : outBase G p h≤G.out d := by
      have Q : atEnd G p (h+1)+G.step≤G.out d := loc.between.2.2
      rw [final_end] at Q
      have W : 12*U+8*G.n+G.offset+2≤G.step := capacity.1.gap
      unfold outBase middle
      omega
    have seam := BandTwin.layout_seam X enc hb keys (fun z => (Bk.cache z).history.length) time η loc massOk
    have E : T=⟨l,right,B₀,B₁⟩ :=
      BandTwin.layout_at X enc hb g base keys (fun z => (Bk.cache z).history.length) time η cap h j p loc
    have out : PanelLease.finish right N g=outBase G p h := by
      have t := seam.2.2.2.2.2.2.2
      change PanelLease.finish T.cut N g=outBase G p h at t
      rw [E] at t
      exact t
    have fitR : PanelLease.finish right N g<2^b := by
      rw [out]
      exact span.trans_lt ((Nat.le_add_right _ _).trans_lt capacity.1.spanFit)
    have fitL : PanelLease.finish L N g<2^b := by
      change right<2^b
      exact (Nat.le_add_right _ _).trans_lt fitR
    have dispAux (l' : ℕ) : pos l' N g 4≤PanelLease.finish l' N g := by
      have z := pos_separate (line:=l') (N:=N) (g:=g) sizes.nonempty
      unfold pos at z ⊢
      omega
    have roof : PanelLease.finish right N g≤(N+2)^exp :=
      (out.le.trans span).trans capacity.2
    have dispR : (BandTwin.cutSite X true b H g right (G.cut (j+2^h)) iota).lease≤(N+2)^exp :=
      (dispAux right).trans roof
    have dispL : (BandTwin.cutSite X false b H g L (G.cut (j+2^h)) iota).lease≤(N+2)^exp := by
      have nx : PanelLease.finish L N g≤PanelLease.finish right N g := by
        change L+ext≤L+ext+ext
        exact Nat.le_add_right _ _
      exact (dispAux L).trans (nx.trans roof)
    have H₀ := BandTwin.layout_directory X enc hb keys (fun z => (Bk.cache z).history.length) time η loc false
    have H₁ := BandTwin.layout_directory X enc hb keys (fun z => (Bk.cache z).history.length) time η loc true
    change T.addr+beginAt false+48≤d ∧
      T.fst.table+2*(T.fst.slots.k*T.fst.slots.L)≤d ∧
      payload T.addr C b r false+T.fst.slots.k*(1+planes r)≤d at H₀
    change T.addr+beginAt true+48≤d ∧
      T.snd.table+2*(T.snd.slots.k*T.snd.slots.L)≤d ∧
      payload T.addr C b r true+T.snd.slots.k*(1+planes r)≤d at H₁
    rw [E] at H₀ H₁
    have X₀ := (image h j p loc).2 false
    have X₁ := (image h j p loc).2 true
    have deck₀ := (show Single _ _ _ _ _ _ _ _ s from X₀).deck
    have deck₁ := (show Single _ _ _ _ _ _ _ _ s from X₁).deck
    simp only [warp,Suffix.pointer,Bool.false_eq_true,ite_false,ite_true,Bool.toNat_false,
      Bool.toNat_true,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at deck₀ deck₁
    have h0 : l+beginAt false+13≤d := by have J : l+beginAt false+48≤d := H₀.1;omega
    have h1 : l+beginAt true+13≤d := by have J : l+beginAt true+48≤d := H₁.1;omega
    have price₀ := Foot.prices X₀ R aligned view' x₀ x₁ p₀ p₁ mx h0
    have price₁ := Foot.prices X₁ R aligned view' x₀ x₁ p₀ p₁ mx h1
    simp only [hmeta,field,Suffix.pointer,Bool.toNat_false,Bool.toNat_true,Nat.zero_mul,Nat.one_mul,
      Nat.add_zero,labels,half] at price₀ price₁
    have lows₀ : BandTwin.Low s B₀ (metadata L N g (srcBase a r n false) (payload l C b r false))
      false r n l d iota :=
      ⟨floor,iotaEnd.trans prefixLo,view'.idx,H₀.1,(source false).trans prefixLo,H₀.2.2,H₀.2.1⟩
    have lows₁ : BandTwin.Low s B₁ (metadata right N g (srcBase a r n true) (payload l C b r true))
      true r n l d iota :=
      ⟨floorR,iotaEnd.trans prefixLo,view'.idx,H₁.1,(source true).trans prefixLo,H₁.2.2,H₁.2.1⟩
    have left := BandTwin.primary_band R.primal mx X pointL lows₀ deck₀ price₀ M sizes small space
      fitL (capSmall false) dispL nativeWidth text
    have rightBank := BandTwin.secondary_band R.primal lane allowed X pointR lows₁ deck₁ price₁ M sizes small space
      fitR (capSmall true) dispR nativeWidth
    rw [E,←out]
    exact ⟨left,rightBank⟩

end
end WMI.Search.Build.Band.Clinic
