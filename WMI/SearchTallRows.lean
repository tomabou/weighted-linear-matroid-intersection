import WMI.SearchTallOrder

/-!
# Right panel on permuted basis rows without changing logical GX slots

The permanent element labels, the pivot queue, and V-transposed cache
remain in their original orders. Only the baseline and the left
broadcast plane of this panel are physically in priority order.
-/
namespace WMI.Search.Gather.Tall.Fixed
open WMI.Search.Gather.Numeric
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock WMI.PivotCache.Seed
variable {E K F₀ F₁ : Type} [Field K] {b h q a p k w d n r m L H valid addr amount off fee : ℕ}
variable {g g' : ℕ} {η : ℝ} {enc : K ≃ Fin q} {P : Twin.Engines enc η g g'}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
variable {s t origin : State b} {side : Bool} {pass : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {vs : Seen} {C : Slots b} {v x : Node}
variable {inner : Cmd} {W : Warp} {U : Site} {before lo inv : ℕ}
variable {vt : ℕ} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}

variable [DecidableEq E] [DecidableEq K]


variable {ρ : Equiv.Perm (Fin r)} {ub bb : ℕ}

structure Picture (enc : K ≃ Fin q) (C : Cache K r n) (ρ : Equiv.Perm (Fin r))
    (s : State b) (ub bb h H : ℕ) (hb : 2^H≤b) : Prop where
  u : Broadcast enc (axes ρ C) s ub (2^H)
  base : BaseTranspose enc (axes ρ C) s bb (2^H) (Nat.two_pow_pos H) hb
  u_end : ub+r*Start.leftStride q r≤h
  b_end : bb+n*Rows.stride r q (2^H)≤h

omit [DecidableEq K] in
theorem live_by_lane {C : Cache K r n} {ids : ℕ → ℕ}
    (R : Fin a → Fin n) (map : ∀ i : Fin a, ids i.val=(R i).val)
    (I : Resident enc C origin H hb ub bb vt h)
    (lanes : L=2^H)
    (interval : before*L+U.off+amount≤r)
    (B : Budget inner enc origin (site U ub bb vt q r H before) M h d fee a C.history.length k amount H ids)
    (ha : 0<a) (hw : 0<k) :
    Core (Tall.command enc inner) origin M (site U ub bb vt q r H before) h d amount fee enc
      (crop (transposed C) R before U.off L k amount) ids := by
  subst L
  exact live_call (U:=U) (before:=before) R map I interval rfl B ha hw


def here (U : Site) (ub bb vt q r H before : ℕ) := Fixed.site U ub bb vt q r H before

omit [DecidableEq K] in
theorem from_picture
    (source : TwinDual.VBank.Live P book origin H hb perm)
    (abi : Z=TwinDual.VBank.Z P r n H perm)
    (size : 2^H≤n+2) (hcell : P.cell n≤h)
    (picture : Picture enc (reverseCache book Z) ρ origin ub bb h H hb) :
    Fixed.Resident enc (axes ρ (reverseCache book Z)) origin H hb ub bb
      (TwinDual.VBank.addr P n true) h := by
  obtain ⟨_,cell⟩ := axes_low source size hcell
  have present : TwinDual.Present P Z book origin H hb := by rw [abi];exact source.axes
  have img : ReverseV.Image enc (reverseCache book Z) origin (TwinDual.VBank.addr P n true) H hb := by
    rw [abi];exact source.factor true
  have count : (reverseCache book Z).history.length≤r+1 := by
    obtain ⟨_,live,_⟩ := (present.one true).packed
    exact live.count
  exact ⟨picture.u,picture.base,no_v_update img,picture.u_end,picture.b_end,cell,
         (length ρ (reverseCache book Z)).trans_le count⟩

set_option maxHeartbeats 180000 in
theorem install
    (source : TwinDual.VBank.Live P book origin H hb perm)
    (abi : Z=TwinDual.VBank.Z P r n H perm)
    (aligned : Twin.Aligned π σ τ book A)
    (size : 2^H≤n+2) (hcell : P.cell n≤h)
    (picture : Picture enc (reverseCache book Z) ρ origin ub bb h H hb)
    (lanes : B.slots.L=2^H)
    (order : Order A ρ B.slots (before*B.slots.L+U.off) amount)
    (interval : before*B.slots.L+U.off+amount≤r)
    (deck : Deck origin true addr (book.cache true).history.length B.slots.L amount
      (site U ub bb (TwinDual.VBank.addr P n true) q r H before))
    (price : Stripe.Static A M B origin true false addr (pointer Z true) h (Numeric.rows book Z true))
    (calls : ∀ v ∈ Dual.inputs true ys, Stripe.Caller A true v)
    (geo : Layout A enc M B U.out h d f true (Dual.inputs true ys)
      (rowID (Numeric.rows book Z true) (Dual.inputs true ys)))
    (gap : Gap b M addr h (Dual.inputs true ys).length B.flags true)
    (budget : Budget inner enc origin (site U ub bb (TwinDual.VBank.addr P n true) q r H before)
      M h B.flags fee (Dual.inputs true ys).length (book.cache true).history.length
      B.slots.k amount H (rowID (Numeric.rows book Z true) (Dual.inputs true ys)))
    (paid : 21*ys.length+24+fee+lateCost B (Dual.inputs true ys).length ≤
      B.loadCost ys.length (Dual.inputs true ys).length)
    (bottom : h≤lo) (leased : lo≤M.line) (input : p+2*ys.length≤lo)
    (width : 20<2^b) :
    Dual.Load (Tall.probe enc inner) Trials.shield origin h B p addr lo d f true ys := by
  have directory := price.directory calls
  have resident := from_picture source abi size hcell picture
  have present : TwinDual.Present P Z book origin H hb := by rw [abi];exact source.axes
  have len' : (axes ρ (reverseCache book Z)).history.length=(book.cache true).history.length :=
    (length ρ (reverseCache book Z)).trans (permute_length _ _)
  let R : Fin (Dual.inputs true ys).length → Fin (cols r n) := chosen Z aligned calls
  let D := crop (transposed (axes ρ (reverseCache book Z))) R before U.off B.slots.L B.slots.k amount
  have len : D.history.length=(book.cache true).history.length :=
    (pull_length _ _).trans ((transposed_length _).trans len')
  rw [←len] at deck
  refine loader (D:=D) (op:=Numeric.code true (Tall.command enc inner)) geo directory
    (Fixed.right_agrees (ρ:=ρ) (off:=U.off) (before:=before) present aligned calls order) ?_ paid bottom leased input width
  rw [←len'] at budget
  have prov := live_by_lane (U:=U) (before:=before) R (chosen_eq Z aligned calls) resident
    lanes interval budget
  have result := Numeric.native (D:=D) (T:=site U ub bb (TwinDual.VBank.addr P n true) q r H before)
    (B:=B) (op:=Tall.command enc inner) gap deck prov
  exact result

end WMI.Search.Gather.Tall.Fixed
