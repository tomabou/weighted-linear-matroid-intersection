import WMI.GXEchoFrame
import WMI.StepBasisPhase

/-! # Step-directory interface over the compact physical sort -/
namespace WMI.PivotCache.Rebase.Register.Generic.Echo
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.Search.Cut
variable {ℓ N : ℕ} {reorder : Cmd} {Γ K A : ℝ} {hb₀ : 2^0≤b}
set_option maxHeartbeats 2600000




def orient (P : Engines e η g h) :=
  Cmd.seq (block laneZero) (.seq (BasisInstall.Boot.fixed P) (ReverseMirror.Place.boot P))

def sortFee (P : Engines e η g h) (r n : ℕ) :=
  2+(BasisInstall.Boot.fixedFee P 0 r n + ReverseMirror.Place.bootFee P r n 0)

/-- Physical right-basis sorting, forward and inverse arrays, packet
map and factor mirror. The input matrix uses the actual current virtual
permutation; the resulting active order uses its inverse. -/
theorem populate [DecidableEq E] (hi : ptr (SortedStep.slot P+3) n<2^b)
    (text : (ReverseMirror.Place.boot P).span<2^b) :
    Populate P hb₀ π σ ℓ z (orient P) (sortFee P r n) (Guard P 0 hb₀ π z) := by
  intro perm B s I empty aligned stamp keys _ time ordered
  have hr := I.room.old.pos
  have hn := I.room.old.rank
  have hL : 2^0≤n+2 := by omega
  have fit := SortedStep.wide P n (hr.trans_le hn) hi
  have cell := SortedStep.headroom P n
  have big : P.cell n≤2^b := by omega
  have bound : z.q.top ≤ 2*Seed.cols r n := by unfold Seed.cols at *;omega
  let w := execute laneZero s
  have eq : w.mem=s.mem := rfl
  have W := keep_below (t:=w) I (fun _ _=>congrFun eq _)
  have lt := tape_low r n
  have low : Seed.limit r n ≤ P.cell n := (Nat.le_add_right _ _).trans
    (I.room.slots_low.trans ((VBank.axes_top I.room hL).trans
      ((Nat.le_add_right _ _).trans (VBank.top_cell P I.room.old))))
  have key : Edit.Initial z w (keybase r n) (fun _=>false) := by
    apply Emit.Old.keep keys
    · rw [List.length_map,Physical.Book.Link.size,stamp.length];omega
    exact fun _ _ _=>congrFun eq _
  obtain ⟨y,tick,ρ,sort,bill,maps,order,_,_,fr⟩ :=
    BasisInstall.Boot.phase_exec (Cold.Primal.ofPresent W) aligned stamp.aligned key bound hL hi rfl rfl
  have start : VBank.top P n = ReverseMirror.Place.start P n := rfl
  have frame : ∀ a : Word b, a.val<VBank.top P n → y.mem a=w.mem a :=
    fun a h => fr a (Or.inl h)
  have Y : Present P (VBank.Z P r n 0 perm) B y 0 hb₀ :=
    keep_below W (fun a h=>frame a (h.trans_le (VBank.axes_top I.room hL)))
  obtain ⟨t,k,boot,_,paid,live,_,last⟩ :=
    ReverseMirror.Place.boot_exec (VBank.initial Y empty) empty maps hL big text
  refine ⟨t,_,.seq (block_exec laneZero s) (.seq sort boot),?_,?_,
    ρ,live,Twin.Book.clean empty,Stage.ActiveOrder.fromSorted aligned.tags (ordered false) order⟩
  · exact_mod_cast (show 2+(tick+k)≤sortFee P r n by unfold sortFee;omega)
  · intro a ha
    have h : a.val<ReverseMirror.Place.start P n ∨ PlaceFixed.slabBase P n 4≤a.val := by
      rw [←start]
      unfold PlaceFixed.slabBase at *
      omega
    exact (last a (h.imp_left (fun t=>t.trans_le (Nat.le_add_right _ _)))).trans
      ((fr a h).trans (congrFun eq a))

end WMI.PivotCache.Rebase.Register.Generic.Echo
