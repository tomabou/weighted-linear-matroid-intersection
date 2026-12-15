import WMI.CostReducedComposer
import WMI.GXCompactPage
import WMI.PivotTwinDualBoundary

/-! Native compact exhaustion: forced dual-bank flush, then the already
pinned digit/profile words are recovered from the physical spill. The
end certificate is for exactly that same RAM endpoint. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.Rebase WMI.PivotCache.Bank
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase.Register WMI.PivotCache.Twin.OuterPins
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h cut y j : ℕ} {a : Problem F r n}
variable {s o : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)} {hb : 1<b}
variable {U : Twin.Book F r keep.card} {out : WMI.Cost.Wide.Semantic.Phase m}
variable {perm : Bool→Fin (Seed.cols r keep.card) ≃ Fin (Seed.cols r keep.card)}
variable {f : V (Kept keep ⊕ Fin r) r→Bool}
local instance : DecidableEq (Kept keep ⊕ Fin r) := Classical.decEq _

def flushCompact (B : Twin.Engines e η g h) :=
  Cmd.seq (boundary B 8) (restore B.reserve)

theorem flush_compact
    (A : Armed (a:=a) (d:=d) B o (by omega)
      (Wide.next m) (ProfileMirror.addr B keep.card) lab cut)
    (L : Rebase.Register.Generic.Page B 0 (by omega : 2^0≤b) (seedEquiv lab)
      (columnEquiv lab) perm (lengthBits r n d-(i+1)) y j f out U s)
    (pins : Image o s (B.cell keep.card))
    (W : ∀ x : Word b, x.val<keybase r keep.card ∨
      (PlaceFixed.slabBase B keep.card 5≤x.val ∧ x.val<B.cell keep.card-2) → s.mem x=o.mem x)
    (full : out.state.deficit=0) (space : B.Fits keep.card b)
    (width : B.cell keep.card<2^b) (txt : (boundary B 8).span<2^b) :
    ∃ t k, Exec (flushCompact B) s k t ∧
      ((k+2:ℕ):ℝ)≤boundaryFee B r keep.card 0 8+(B.reserve+11:ℕ) ∧
      Nonempty (CycleEnd B m out full lab (ProfileMirror.addr B keep.card) o t hb) := by
  let z := VBank.Z B r keep.card 0 perm
  let k := keep.card
  obtain ⟨v,cpu,E,_,toll,Ready,empty,fr,_⟩ :=
    boundary_exec L.live.axes space L.slack (PlaceFixed.key_slot B perm) txt
  have Rm := Ready.room
  have ol := Rm.old.low false
  have hi := PlaceFixed.slab_entry B Rm.old
  have top : stop z q 0≤VBank.top B k :=
    VBank.axes_top Rm (by change 1≤k+2;omega)
  have keyLo : keybase r k+8*(k+r+r)≤Seed.limit r k := tape_low r k
  have fitP : B.cell k<2^b := width
  have cTop : VBank.top B k+2≤B.cell k := VBank.top_cell B Rm.old
  have small : Seed.limit r k<2^b :=
    ((Nat.le_add_right _ _).trans (Rm.slots_low.trans top)).trans_lt (by omega)
  have low : Seed.limit r k≤start g h k false := (Nat.le_add_right _ _).trans ol
  have rank : 0<r := Rm.old.pos
  have pFit : 2≤B.cell k := by omega
  have park : Image o v (B.cell k) := pins.move (fun a l u=>fr a (.inr (by
    change stop z q 0≤a.val
    change B.cell k-2≤a.val at l
    omega))) width
  obtain ⟨t,E',ports,mem,_⟩ := restore_exec Ready.cols pFit width park
  have H : Present B (Cold.Enter.layout B r k 0 perm) U.clear t 0 (by omega) := by
    exact keep_below Ready (fun x _=>congrFun mem x)
  have keepLow (x : Word b) (h : x.val<Seed.limit r k) :
      t.mem x=s.mem x := (congrFun mem x).trans (fr x (.inl (h.trans_le low)))
  have inputRoom : scratch r k+k+r<2^b := by unfold Seed.limit Seed.second Seed.first Slots.base at small;omega
  have space₀ : scratch r k+k+r≤Seed.limit r k := by
    unfold Seed.limit Seed.second Seed.first Slots.base
    omega
  have space₁ : scratch r k+k+r≤keybase r k := by
    change scratch r k+k+r≤(First.layout r k).key
    simp only [First.layout]
    omega
  have input := A.input.frame inputRoom (fun x (hx : x.val<scratch r k+k+r) =>
    (keepLow _ (hx.trans_le space₀)).trans (W x (.inl (hx.trans_le space₁))))
  have keepHigh (x : Word b) (l : ProfileMirror.addr B k≤x.val) (u : x.val<ProfileMirror.addr B k+(k+1)) :
      t.mem x=o.mem x := by
    have L₀ : stop z q 0≤x.val := top.trans (hi.2.1.trans l)
    have H₀ : x.val<B.cell k-2 := by
      have E : ProfileMirror.addr B k+(k+1)=B.cell k-2 := hi.2.2
      omega
    exact (congrFun mem x).trans ((fr x (.inr L₀)).trans (W x (.inr ⟨hi.1.trans l,H₀⟩)))
  have P₀ := A.profile
  have mirror : Profile t (ProfileMirror.addr B k) lab := by
    have ww : ProfileMirror.addr B k+1+k≤2^b := P₀.fit
    refine ⟨ports.2.1.trans P₀.load,?_,?_,ww⟩
    · have a : ProfileMirror.addr B k<2^b := by omega
      rw [keepHigh _ (word_exact a).ge (by rw [word_exact a];omega)]
      exact P₀.count
    · intro x
      have hx := x.isLt
      have a : Gather.selected (ProfileMirror.addr B k) x.val<2^b := by unfold Gather.selected;omega
      rw [keepHigh _ (by rw [word_exact a];unfold Gather.selected;omega)
        (by rw [word_exact a];unfold Gather.selected;omega)]
      exact P₀.labels x
  have keys : Edit.Initial out t (keybase r k) f := by
    apply Emit.Old.keep L.keys
    · rw [List.length_map,Physical.Book.Link.size,L.stamp.length]
      change keybase r k+4*(2*(k+r+r))<2^b
      omega
    intro x _ hx
    rw [List.length_map,Physical.Book.Link.size,L.stamp.length] at hx
    change x.val<keybase r k+4*(2*(k+r+r)) at hx
    exact keepLow _ (by omega)
  have Tags (x : Kept keep ⊕ Fin r) : out.p.tag (.inl x)=number lab x :=
    L.aligned.tags (.inl x)
  have weights (x : Kept keep ⊕ Fin r) : t.mem (word b ((First.layout r k).wt+number lab x))=
      Signed.enc b ((Wide.next m).w x) := by
    have occurrence := number_lt (lab:=lab) x
    have hk : (First.layout r k).wt+number lab x<Seed.limit r k := by
      unfold First.layout Seed.limit Seed.second Seed.first Slots.base
      dsimp
      omega
    rw [keepLow _ (by rw [word_exact (hk.trans small)];exact hk)]
    have w := L.wages x
    rw [Tags] at w
    exact w
  have scalar := close_scalar full L.stamp.aligned Tags keys weights
  refine ⟨t,cpu+(B.reserve+11),.seq E E',?_,⟨⟨_,perm,H,L.aligned.clear,empty,mirror,input,scalar,ports.1⟩⟩⟩
  have H : (cpu:ℝ)+2≤boundaryFee B r keep.card 0 8 := by exact_mod_cast toll
  push_cast
  linarith only [H]

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

