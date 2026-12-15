import WMI.SearchNumericMatch

/-!
# Using the suspended numerical state of the previous epoch

The two calls below read the same bank images as the pivot queue.
A parked anchor is not an input register of the search controller.
It appears here only to transfer its resident-memory invariant.
-/
namespace WMI.Search.Gather.Numeric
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
variable {inner : Cmd} {T : Warp} {U : Site} {before lo inv : ℕ}

def location (Z : TwinDual.Layout r n) (U : Site) (q L g g' before : ℕ) (side : Bool) :=
  if side then
    U.rev (Bank.raw (Twin.side g g' true) n) (Z.data true).u (Z.data true).base
      q r (cols r n) L before
  else U.fwd (Bank.raw (Twin.side g g' false) n) q r (cols r n) L before

theorem temp_low (present : TwinDual.Present P Z book origin H hb)
    (low : TwinDual.stop Z q H≤h) (side : Bool) :
    Start.offset (Mirror.head (Bank.raw (Twin.side g g' side) n) r)
      q r (cols r n) (2^H)≤h :=
  (present.room.ts side).trans ((present.room.scanOrder side).trans
    ((present.room.revStop side).trans low))

theorem left_core (R : Fin m → Fin r)
    (map : ∀ i : Fin m, pass i.val=(R i).val)
    (present : TwinDual.Present P Z book origin H hb)
    (low : TwinDual.stop Z q H≤h)
    (lanes : L=2^H)
    (interval : before*L+U.off+amount≤cols r n)
    (shape : T=location Z U q L g g' before false)
    (res : Resources enc false inner origin T M h d fee m
      (book.cache false).history.length k L amount (cols r n) pass)
    (hn : 0<m) (hk : 0<k) :
    Core (product false enc inner) origin M T h d amount fee enc
      (crop (forwardCache book Z) R before U.off L k amount) pass := by
  subst L
  obtain ⟨v,mem,saved⟩ := parked (present.one false).packed
  apply Core.move _ mem
  refine normalCore R map interval saved (temp_low present low false) shape ?_ hn hk
  rw [forwardCache,permute_length]
  exact res.move mem

theorem right_core (R : Fin m → Fin (cols r n))
    (map : ∀ i : Fin m, pass i.val=(R i).val)
    (present : TwinDual.Present P Z book origin H hb)
    (low : TwinDual.stop Z q H≤h)
    (lanes : L=2^H)
    (interval : before*L+U.off+amount≤r)
    (shape : T=location Z U q L g g' before true)
    (coords : Slice.Coordinate origin U.radix (cols r n) L 0)
    (span : U.radix+2*(cols r n)≤h)
    (res : Resources enc true inner origin T M h d fee m
      (book.cache true).history.length k L amount (cols r n) pass)
    (hn : 0<m) (hk : 0<k) :
    Core (product true enc inner) origin M T h d amount fee enc
      (crop (transposed (reverseCache book Z)) R before U.off L k amount) pass := by
  subst L
  obtain ⟨v,mem,saved⟩ := parked (present.one true).packed
  let W := Z.data true
  have copies : Back enc (reverseCache book Z) origin (Nat.two_pow_pos H) hb W.u W.base U.radix :=
    ⟨(present.one true).u,(present.one true).base,coords⟩
  have upper := (present.room.revStop true).trans low
  have base := (present.room.base_end true).trans upper
  have count : (reverseCache book Z).history.length≤r+1 := by
    obtain ⟨_,live,_⟩ := (present.one true).packed
    exact live.count
  have ulo := (Nat.add_le_add_left (Nat.mul_le_mul_right (Rows.stride r q (2^H)) count)
    (Z.data true).u).trans ((present.room.u_end true).trans upper)
  have fit : h<2^b := by
    obtain ⟨N,space,valid,time,α,_,room,_⟩ := res.budget hn (k-1) (by omega)
    obtain ⟨_,_,_,_,_,_,_⟩ := room.separate
    omega
  have current := copies.keep (s:=v) ulo base span fit (fun x _ => congrFun mem x)
  apply Core.move _ mem
  refine reverseCore R map interval saved (temp_low present low true)
    current ulo base span shape ?_ hn hk
  rw [reverseCache,permute_length]
  exact res.move mem

end WMI.Search.Gather.Numeric
