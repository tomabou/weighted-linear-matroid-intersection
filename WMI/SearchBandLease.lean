import WMI.SearchBandTwin
import WMI.SearchPanelSourceBounds

/-! Link the exact cut-dependent native panels to their arithmetic
resources. The tape obligations are the metadata/price images consumed
by the same machine code; no numerical products or row IDs appear in the
preflight descriptors. -/
namespace WMI.Search.Build.BandTwin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.GX WMI.GX.Net WMI.GX.Net.Lane
open WMI.Search.Cut WMI.Search.Nested.Dispatch WMI.Search.Gather WMI.Search.Gather.Numeric
open WMI.PivotCache WMI.PivotCache.TwinDual WMI.PivotCache.Seed
open WMI.Search.Build.PanelLease
noncomputable section
set_option maxHeartbeats 3000000
variable {K E F₀ F₁ : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {r n b q H g e G₀ G₁ lo hi addr frontier lline records sources targets iota exp cw : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable {enc : K ≃ Fin q} {α time η : ℝ} {P : Twin.Engines enc α G₀ G₁} {hb : 2^H≤b}
variable {book : Twin.Book K r n} {s : State b} {π : (E ⊕ Fin r)≃Fin (cols r n)}
variable {perm : Bool→Fin (cols r n)≃Fin (cols r n)} {ρ : Equiv.Perm (Fin r)}
variable {X : Shape A n} {caps : Budget} {inner : Cmd}

abbrev span (X : Shape A n) (side : Bool) (lo hi : ℕ) := first X side lo-first X side hi

def cutSite (X : Shape A n) (side : Bool) (b H g lline hi iota : ℕ) : Site :=
  site lline (cols r n+b) g iota (first X side hi) (2^H)

def before (X : Shape A n) (side : Bool) (hi H : ℕ) := first X side hi/(2^H)

theorem cut_start (X : Shape A n) (side : Bool) (hi : ℕ) :
    before X side hi H*2^H+(cutSite X side b H g lline hi iota).off=first X side hi := by
  unfold before cutSite site
  change (first X side hi/2^H)*2^H+first X side hi%2^H=first X side hi
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem cut_range (X : Shape A n) (side : Bool) (lo hi : ℕ) :
    before X side hi H*2^H+(cutSite X side b H g lline hi iota).off+span X side lo hi
      ≤width r n side := by
  rw [cut_start]
  have lo' := Band.first_le (A:=A) (side:=side) (w:=width r n side) (pos:=X.pos side) (k:=lo)
  have hi' := Band.first_le (A:=A) (side:=side) (w:=width r n side) (pos:=X.pos side) (k:=hi)
  change first X side lo≤width r n side at lo'
  change first X side hi≤width r n side at hi'
  change first X side hi+(first X side lo-first X side hi)≤width r n side
  omega

structure Low (S : State b) (B : Panel b) (M : Meta) (side : Bool)
    (r n addr frontier iota : ℕ) : Prop where
  line : frontier≤M.line
  selected : iota+cols r n≤frontier
  table : IndexCopy.Index S iota (cols r n) id
  header : addr+beginAt side+48≤frontier
  source : M.sources+Numeric.degree r n side*planes r≤frontier
  target : M.targets+B.slots.k*(1+planes r)≤frontier
  records : B.table+2*(B.slots.k*B.slots.L)≤frontier

def MatRun (enc : K ≃ Fin q) (inner : Cmd) (e exp cw : ℕ) (time η : ℝ) : Prop :=
  ∀ {p k w N b base : ℕ} {up : ℕ} {s : State b},
    p≤N → k≤N → w≤N → base≤(N+2)^exp → base+(N+2)^e<2^b →
    wordBits cw N≤b → Call.Args s (word b base) (p*k+k*w) up 0 (p*k) p k w →
    ∃ t ticks ptr outStep, Exec inner s ticks t ∧ ((ticks+1:ℕ):ℝ)≤time*(1+Tile.work p k w η) ∧
      Call.Product enc s t (word b base) ((N+2)^e) 0 (p*k) p k w ptr outStep

def numericBill (side : Bool) (q a k y H : ℕ) (time η : ℝ) : ℕ :=
  CrossingBill.numerical side q a k y H +
    ⌈time*(1+(if side then Tile.work y k (Rows.parts a (2^H)) η
        else Tile.work a k (Rows.parts y (2^H)) η))⌉₊

theorem left_bill (q a k y H : ℕ) (time η : ℝ) :
    time*(1+Tile.work a k (Rows.parts y (2^H)) η)+
      (Numeric.overhead false q a k (Rows.parts y (2^H)):ℝ)+129≤
      (numericBill false q a k y H time η:ℝ) := by
  simp only [numericBill,CrossingBill.numerical,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_ofNat]
  linarith only [Nat.le_ceil (time*(1+Tile.work a k (Rows.parts y (2^H)) η))]

theorem right_bill (q a k y H : ℕ) (time η : ℝ) :
    time*(1+Tile.work y k (Rows.parts a (2^H)) η)+
      (Tall.overhead q a k y H (Rows.parts y (2^H)):ℝ)+129≤
      (numericBill true q a k y H time η:ℝ) := by
  simp only [numericBill,CrossingBill.numerical,ite_true,Nat.cast_add,Nat.cast_ofNat]
  linarith only [Nat.le_ceil (time*(1+Tile.work y k (Rows.parts a (2^H)) η))]

theorem primary_band
    (R : VBank.Live P book s H hb perm)
    (low : TwinDual.stop (VBank.Z P r n H perm) q H≤frontier)
    (X : Shape A n)
    (matching : ∀ j, X.pos false (.target false (A.p.tag (.inl j)))=
      (((VBank.Z P r n H perm).data false).perm.symm (π (.inl j))).val)
    (D : Low s (makePanel enc X false hb g lline records lo hi (book.cache false).history.length time η)
      (metadata lline (cols r n+b) g sources targets) false r n addr frontier iota)
    (deck : Deck s false addr (book.cache false).history.length (2^H) (span X false lo hi)
        (location (VBank.Z P r n H perm) (cutSite X false b H g lline hi iota) q (2^H)
          G₀ G₁ (before X false hi H) false))
    (prices : Stripe.Static A (metadata lline (cols r n+b) g sources targets)
      (makePanel enc X false hb g lline records lo hi (book.cache false).history.length time η)
      s false false addr (pointer (VBank.Z P r n H perm) false) frontier
      (Numeric.rows book (VBank.Z P r n H perm) false))
    (Mat : MatRun enc inner e exp cw time η) (sizes : Sizes b q (cols r n+b) g)
    (small : Sizes b q (cols r n+b) e) (le : (cols r n+b+2)^e≤slab (cols r n+b) g)
    (fit : PanelLease.finish lline (cols r n+b) g<2^b) (cap : caps false≤cols r n)
    (disp : (cutSite X false b H g lline hi iota).lease≤(cols r n+b+2)^exp)
    (width : wordBits cw (cols r n+b)≤b)
    (text : (Numeric.product false enc inner).span<2^b) :
    Primary P inner A π book (VBank.Z P r n H perm) s
      (makePanel enc X false hb g lline records lo hi (book.cache false).history.length time η)
      caps lo hi H addr frontier lline (PanelLease.finish lline (cols r n+b) g) := by
  let C := cols r n
  let M := metadata lline (C+b) g sources targets
  let T := cutSite X false b H g lline hi iota
  let y := span X false lo hi
  let J := before X false hi H
  let B := makePanel enc X false hb g lline records lo hi (book.cache false).history.length time η
  let W := location (VBank.Z P r n H perm) T q (2^H) G₀ G₁ J false
  let hist := (book.cache false).history.length
  have off : T.off<2^H := Nat.mod_lt _ (Nat.two_pow_pos H)
  have eq : J*2^H+T.off=first X false hi := cut_start _ _ _
  have spanEnd : J*2^H+T.off+y≤C := cut_range X false lo hi
  have yC : y≤C := by omega
  have pC : B.slots.k≤C := (Rows.parts_le (Nat.two_pow_pos H)).trans yC
  have histR : hist≤r+1 := by
    obtain ⟨_,live,_⟩ := (R.axes.one false).packed
    simpa only [hist,CrossBlock.permute_length] using live.count
  have hr : 0<r := R.axes.room.old.pos
  have hc : r+1≤C := by unfold C Seed.cols;omega
  have alloc : Allocation A enc M B false lo hi T.out addr frontier
      (PanelLease.finish lline (C+b) g) n (caps false) :=
    allocation (enc:=enc) (slots:=B.slots) (cost:=B.loadCost) sizes (by omega) (by omega) (by omega) rfl D.source D.target D.records D.header D.line fit
  have ord : Numeric.Ordered A π (VBank.Z P r n H perm) B.slots false (J*B.slots.L+T.off) y := by
    change Numeric.Ordered A π (VBank.Z P r n H perm) _ false (J*2^H+T.off) y
    rw [eq]
    exact Band.left_order (hb:=hb) (X.inc false) matching
  have fits : J*B.slots.L+T.off+y≤(if false then r else C) := spanEnd
  have port : Ports W M lline (C+b) g iota := forward_ports T rfl _ _ _ _ _ _ _
  refine ⟨⟨M,T,J,y,alloc,⟨low,rfl,ord,fits,(by intro E;cases E),deck,prices⟩,le_rfl,?_⟩⟩
  intro v z ids nz idsR
  let fee := numericBill false q z hist y H time η
  have qc : z≤C := nz.trans cap
  have tabs : max hist (max z B.slots.k)≤C := by omega
  have iEnd : iota+max hist (max z B.slots.k)≤frontier := (Nat.add_le_add_left tabs _).trans D.selected
  refine ⟨fee,?_,?_⟩
  · exact left_resources Mat port sizes small le (by omega) (by omega) (by omega)
      hb (Nat.two_pow_pos H) off D.line iEnd fit rfl
      (fun j h => forward_source R.axes low histR spanEnd h.symm)
      (Tall.identity_sub D.table tabs) idsR disp width text (left_bill q z hist y H time η)
  · let Q := ⌈time*(1+Tile.work z hist (Rows.parts y (2^H)) η)⌉₊
    let N := CrossingBill.numerical false q z hist y H
    have hp : fee=N+Q := rfl
    change 21*v+24+fee+lateCost B z≤21*v+24+lateCost B z+N+Q
    omega

theorem secondary_band
    (R : VBank.Live P book s H hb perm)
    (lanes : 2^H≤n+2) (low : P.cell n≤frontier)
    (X : Shape A n)
    (matching : ∀ j : Fin r, X.pos true (.target true (A.p.tag (A.state.b₁ j)))=(ρ.symm j).val)
    (D : Low s (makePanel enc X true hb g lline records lo hi (book.cache true).history.length time η)
      (metadata lline (cols r n+b) g sources targets) true r n addr frontier iota)
    (deck : Deck s true addr (book.cache true).history.length (2^H) (span X true lo hi)
        (Tall.Fixed.site (cutSite X true b H g lline hi iota) (ReverseMirror.Place.u P n)
          (ReverseMirror.Place.baseline P n) (VBank.addr P n true) q r H (before X true hi H)))
    (prices : Stripe.Static A (metadata lline (cols r n+b) g sources targets)
      (makePanel enc X true hb g lline records lo hi (book.cache true).history.length time η)
      s true false addr (pointer (VBank.Z P r n H perm) true) frontier
      (Numeric.rows book (VBank.Z P r n H perm) true))
    (Mat : MatRun enc inner e exp cw time η) (sizes : Sizes b q (cols r n+b) g)
    (small : Sizes b q (cols r n+b) e) (le : (cols r n+b+2)^e≤slab (cols r n+b) g)
    (fit : PanelLease.finish lline (cols r n+b) g<2^b) (cap : caps true≤cols r n)
    (disp : (cutSite X true b H g lline hi iota).lease≤(cols r n+b+2)^exp)
    (width : wordBits cw (cols r n+b)≤b) :
    Secondary P inner A ρ book (VBank.Z P r n H perm) s
      (makePanel enc X true hb g lline records lo hi (book.cache true).history.length time η)
      caps lo hi H addr frontier lline (PanelLease.finish lline (cols r n+b) g)
      (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n) := by
  let C := cols r n
  let M := metadata lline (C+b) g sources targets
  let T := cutSite X true b H g lline hi iota
  let y := span X true lo hi
  let J := before X true hi H
  let B := makePanel enc X true hb g lline records lo hi (book.cache true).history.length time η
  let W := Tall.Fixed.site T (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n)
      (VBank.addr P n true) q r H J
  let hist := (book.cache true).history.length
  have off : T.off<2^H := Nat.mod_lt _ (Nat.two_pow_pos H)
  have eq : J*2^H+T.off=first X true hi := cut_start _ _ _
  have spanEnd : J*2^H+T.off+y≤r := cut_range X true lo hi
  have yr : y≤r := by omega
  have hr : 0<r := R.axes.room.old.pos
  have hc : r+1≤C := by unfold C Seed.cols;omega
  have pC : B.slots.k≤C := (Rows.parts_le (Nat.two_pow_pos H)).trans (yr.trans (by omega))
  have histR : hist≤r+1 := by
    obtain ⟨_,live,_⟩ := (R.axes.one true).packed
    simpa only [hist,CrossBlock.permute_length] using live.count
  have alloc : Allocation A enc M B true lo hi T.out addr frontier
      (PanelLease.finish lline (C+b) g) n (caps true) :=
    allocation (enc:=enc) (slots:=B.slots) (cost:=B.loadCost) sizes (by omega) (by omega) (by omega) rfl D.source D.target D.records D.header D.line fit
  have ord : Tall.Fixed.Order A ρ B.slots (J*B.slots.L+T.off) y := by
    change Tall.Fixed.Order A ρ _ (J*2^H+T.off) y
    rw [eq]
    exact Band.right_order (hb:=hb) (X.inc true) matching
  have port : Ports W M lline (C+b) g iota := tall_ports T rfl _ _ _ _ _ _ _
  refine ⟨⟨M,T,J,y,alloc,rfl,ord,spanEnd,deck,prices,le_rfl,?_⟩⟩
  intro v z ids nz idsR
  let fee := numericBill true q z hist y H time η
  have qc : z≤C := nz.trans cap
  have tabs : max (max y hist) (max z B.slots.k)≤C := by omega
  have iEnd : iota+max (max y hist) (max z B.slots.k)≤frontier := (Nat.add_le_add_left tabs _).trans D.selected
  refine ⟨fee,?_,?_⟩
  · exact right_resources Mat port rfl sizes small le (by omega) (by omega) (by omega)
      hb off D.line iEnd fit rfl
      (fun j h => tall_source R lanes low histR spanEnd h.symm)
      (Tall.identity_sub D.table tabs) idsR disp width (right_bill q z hist y H time η)
  · let Q := ⌈time*(1+Tile.work y hist (Rows.parts z (2^H)) η)⌉₊
    let N := CrossingBill.numerical true q z hist y H
    have hp : fee=N+Q := rfl
    change 21*v+24+fee+lateCost B z≤21*v+24+lateCost B z+N+Q
    omega

end
end WMI.Search.Build.BandTwin
