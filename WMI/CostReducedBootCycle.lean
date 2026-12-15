import WMI.CostReducedFlushCompact
import WMI.GXCompactLap

/-! The compact RAM loop really starts from the two saved banks produced
at a digit boundary: three outer words are spilled, the register file
and mask are created, and both journals have zero history. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.Rebase WMI.PivotCache.Bank
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase.Register WMI.PivotCache.Twin.OuterPins
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h cut y j : ℕ} {a : Problem F r n}
variable {o : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)} {hb : 1<b}
local instance : DecidableEq (Kept keep ⊕ Fin r) := Classical.decEq _

def bootCompact (B : Twin.Engines e η g h) (y j : ℕ) :=
  Cmd.seq (save B.reserve) (fresh B.reserve y j .boot)

def bootCompactTicks (B : Twin.Engines e η g h) (r k y j : ℕ) :=
  B.reserve+11+(cost B.reserve y j .boot+ResetMask.length r (k+r))

theorem boot_compact
    (A : Armed (a:=a) (d:=d) B o (by omega)
      (Wide.next m) (ProfileMirror.addr B keep.card) lab cut)
    (limit : B.cell keep.card+5+(keep.card+r+r)<2^b)
    (weights : Budget m) :
    let u := compactBoot (Wide.next m) lab cut
    let U := compactBook (Wide.next m) lab
    ∃ t, Exec (bootCompact B y j) o (bootCompactTicks B r keep.card y j) t ∧
      Rebase.Register.Generic.Page B 0 (by omega : 2^0≤b) (seedEquiv lab)
        (columnEquiv lab) (identityOrder r keep.card) (lengthBits r n d-(i+1)) y j (fun _=>false) u U t ∧
      Image o t (B.cell keep.card) ∧
      (∀ x : Word b, x.val<Seed.limit r keep.card ∨
        (VBank.top B keep.card≤x.val ∧ x.val<B.cell keep.card-2) → t.mem x=o.mem x) := by
  intro u U
  let R := A.banks.room
  have width : B.cell keep.card<2^b := by omega
  have c : 2≤B.cell keep.card := by have := VBank.top_cell B R.old;omega
  have hr := R.old.pos
  have lim : stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0+2≤B.cell keep.card := by
    have T := VBank.axes_top R (by change 1≤keep.card+2;omega)
    have H := VBank.top_cell B R.old
    change stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0≤VBank.top B keep.card at T
    omega
  have lo : Seed.limit r keep.card≤B.cell keep.card-2 :=
    ((Nat.le_add_right _ _).trans R.slots_low).trans (by omega)
  have low : Seed.limit r keep.card<2^b := lo.trans_lt (by omega)
  obtain ⟨v,E,pin,frame,_⟩ := save_exec A.banks.cols c width
  have D := keep_below (t:=v) A.banks
    (fun z hz=>frame _ (.inl (by change z.val<B.cell keep.card-2;omega)))
  have empty : U.Empty := fun _=>rfl
  have ali : Twin.Aligned (seedEquiv lab) (columnEquiv lab) (columnEquiv lab) U u := A.align
  have stamp : Rebase.Register.Generic.Stamp (columnEquiv lab) (lengthBits r n d-(i+1)) u :=
    weights.begin hr
  have init : StateIn v r keep.card u.state.deficit 0 u.q.top (B.cell keep.card) .boot :=
    ⟨D.rows,D.cols,(Wide.next m).initial_deficit,rfl,rfl⟩
  obtain ⟨t,Q,out,V,M,deficit,cursor,fm⟩ := Rebase.Register.Generic.install
    (y:=y) (j:=j) D empty ali init rfl stamp.aligned.normal stamp.length
      (by change stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0≤B.cell keep.card+4;omega) limit
  have back : Image o t (B.cell keep.card) := pin.move
    (fun x _ h=>fm x (.inl (by change x.val≤B.cell keep.card at h;omega))) width
  have old (z : Word b) (h : z.val<Seed.limit r keep.card) : t.mem z=o.mem z :=
    (fm z (.inl (by omega))).trans (frame z (.inl (by change z.val<B.cell keep.card-2;omega)))
  have limKeys : keybase r keep.card+8*(keep.card+r+r)≤Seed.limit r keep.card := tape_low r keep.card
  have keys : Edit.Initial u t (keybase r keep.card) (fun _=>false) := by
    apply Emit.Old.keep A.keys
    · rw [List.length_map,Physical.Book.Link.size,stamp.length]
      change keybase r keep.card+4*(2*(keep.card+r+r))<2^b
      omega
    intro z _ hz
    rw [List.length_map,Physical.Book.Link.size,stamp.length] at hz
    change z.val<keybase r keep.card+4*(2*(keep.card+r+r)) at hz
    exact old _ (by omega)
  have wages : Rebase.Register.Generic.Wages u keep.card t := by
    intro x
    have ht : u.p.tag (.inl x)=number lab x := compact_tag _
    have bound := number_lt (lab:=lab) x
    have hi : (First.layout r keep.card).wt+number lab x<Seed.limit r keep.card := by
      unfold First.layout Seed.limit Seed.second Seed.first Slots.base
      dsimp
      omega
    rw [ht,old _ (by rw [word_exact (hi.trans low)];exact hi)]
    exact A.weight x
  have keepWall (x : Word b) (hx : x.val<Seed.limit r keep.card ∨
      (VBank.top B keep.card≤x.val ∧ x.val<B.cell keep.card-2)) : t.mem x=o.mem x := by
    rcases hx with l|h
    · exact old _ l
    · exact (fm _ (.inl (by omega))).trans (frame _ (.inl h.2))
  have zero : (t.reg 141).val=0 := by rw [out.args.low,word_val,Nat.zero_mod]
  refine ⟨t,.seq E Q,⟨V,Twin.Book.clean empty,?_,ali,stamp,?_,cursor,by omega,deficit,M,keys,wages⟩,back,keepWall⟩
  · exact (empty false).trans (empty true).symm
  · rw [zero];exact out

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

