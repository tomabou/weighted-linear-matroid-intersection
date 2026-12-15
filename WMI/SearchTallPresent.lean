import WMI.SearchTallClock
import WMI.PivotTwinVBank

/-!
# The two numerical banks are the ones modified by the pivot queue

Feeding a live V-transposed tape is explicit here, including its
physical slab and word bound. No hypothetical low-rank factor
oracle or permanent matrix populated with query answers is needed.
-/
namespace WMI.Search.Gather.Tall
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

def location (Z : TwinDual.Layout r n) (U : Site) (vt q H g g' before : ℕ) :=
  site U (Bank.raw (Twin.side g g' true) n) (Z.data true).base vt q r H before

theorem right (R : Fin m → Fin (cols r n))
    (map : ∀ i : Fin m, pass i.val=(R i).val)
    (present : TwinDual.Present P Z book origin H hb)
    (low : TwinDual.stop Z q H≤h)
    (image : ReverseV.Image enc (reverseCache book Z) origin vt H hb)
    (vlow : vt+(cols r n)*ReverseV.stride r q H≤h)
    (lanes : L=2^H)
    (interval : before*L+U.off+amount≤r)
    (shape : W=location Z U vt q H g g' before)
    (res : Budget inner enc origin W M h d fee m
      (book.cache true).history.length k amount H pass)
    (hn : 0<m) (hk : 0<k) :
    Core (command enc inner) origin M W h d amount fee enc
      (crop (transposed (reverseCache book Z)) R before U.off L k amount) pass := by
  subst L
  obtain ⟨v,mem,saved⟩ := parked (present.one true).packed
  let W' := Z.data true
  have upper := (present.room.revStop true).trans low
  have base := (present.room.base_end true).trans upper
  have count : (reverseCache book Z).history.length≤r+1 := by
    obtain ⟨_,live,_⟩ := (present.one true).packed
    exact live.count
  have ulo := (Nat.add_le_add_left (Nat.mul_le_mul_right (Rows.stride r q (2^H)) count)
    W'.u).trans ((present.room.u_end true).trans upper)
  have resident : Resident enc (reverseCache book Z) v H hb
      (Bank.raw (Twin.side g g' true) n) W'.base W'.u vt h := by
    refine ⟨saved,?_,?_,?_,temp_low present low true,ulo,base,vlow,count⟩
    · intro i j z;unfold hit;rw [mem];exact (present.one true).u i j z
    · intro i j z;unfold hit;rw [mem];exact (present.one true).base i j z
    · intro i j z;unfold hit;rw [mem];exact image i j z
  apply Core.move _ mem
  refine live_call R map resident interval shape ?_ hn hk
  rw [reverseCache,permute_length]
  exact res.move mem

theorem axes_low
    (source : TwinDual.VBank.Live P book origin H hb perm)
    (size : 2^H≤n+2) (hcell : P.cell n≤h) :
    TwinDual.stop (TwinDual.VBank.Z P r n H perm) q H≤h ∧
    TwinDual.VBank.addr P n true+(cols r n)*ReverseV.stride r q H≤h := by
  have after := TwinDual.VBank.after source.axes.room size true
  have num := TwinDual.PlaceFixed.vTranspose_guard_fits (H:=H) source.axes.room.old
  have limit := TwinDual.PlaceFixed.slab_limit P source.axes.room.old
  have bound : TwinDual.VBank.addr P n true+(cols r n)*ReverseV.stride r q H≤h := by
    simp only [TwinDual.VBank.addr,TwinDual.VBank.slot,ite_true,TwinDual.PlaceFixed.slabBase,ReverseV.stride,
      Nat.succ_mul] at num limit ⊢
    omega
  exact ⟨after.trans ((Nat.le_add_right _ _).trans bound),bound⟩

end WMI.Search.Gather.Tall
