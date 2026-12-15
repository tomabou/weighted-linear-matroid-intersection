import WMI.GXCompactPrepare

/-! # After live edits: deriving every register for the compact restart -/
namespace WMI.PivotCache.Rebase.Register.Generic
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

private theorem keptHeads (run : Exec (Twin.prepare j) s k t) (hd : Header s n)
    (i : Reg) (hi : i=170 ∨ i=226 ∨ i=230) : t.reg i=s.reg i := by
  cases run with
  | seq a z =>
    cases z with
    | seq m c =>
      obtain rfl := Parser.run_block a
      obtain rfl := Parser.run_block m
      obtain rfl := Parser.run_block c
      have := (position_exec j (s:=execute SeedRAM.ColdStart.position s) (N:=n) hd).2.2
      rcases hi with rfl|rfl|rfl
      all_goals exact this _ (by decide) (by decide) (by decide) (by decide)

variable [DecidableEq E]

theorem ready (I : Present P Z B s H hb) (len : u.q.labels.length=n+r)
    (clock : s.reg 226=word b (u.q.top+es.length))
    (price : s.reg 230=word b (keybase r n))
    (base : Plate.Base u s (keybase r n) (space P r n) es f (Atlas.sources r n))
    (wages : ∀ j, s.mem (word b ((First.layout r n).wt+u.p.tag (.inl j)))=Signed.enc b (c.w j)) :
    ∃ t, Exec (Register.jump P.reserve) s (P.reserve+50) t ∧ t.mem=s.mem ∧
      t.reg 141=word b 0 ∧ t.reg 170=s.reg 170 ∧ Resident P n u es f t := by
  obtain ⟨v,go,mem,V,_,_⟩ := Twin.header_hooks I.rows I.cols P.reserve
  have h := keptHeads go (show Header s n from I.cols)
  have top := h 226 (by decide)
  have prices := h 230 (by decide)
  have flag := h 170 (by decide)
  let t := execute adapter v
  have head : v.reg 100=word b (Atlas.sources r n false) := V.labels
  have N : v.reg 140=word b (n+r) := V.limit
  have C : v.reg 142=word b (P.cell n) := V.dest
  have R : v.reg 102=word b r := V.rows
  have cols : t.reg 91=word b (n+r+r) := by
    change Bin.eval .add (v.reg 140) (v.reg 102)=_
    rw [N,R,wAdd]
  have count : adapter.length=9 := rfl
  have cost := Exec.seq go (block_exec adapter v)
  rw [count,show P.reserve+41+9=P.reserve+50 by omega] at cost
  have lo : (First.layout r n).wt + u.q.labels.length ≤ space P r n := by
    apply le_trans _ base.fit
    rw [len]
    unfold keybase First.layout
    dsimp;omega
  refine ⟨t,cost,mem,V.low,flag,?_,base.keep (fun x _ => congrFun mem x),lo,
    fun j => (congrFun mem _).trans (wages j)⟩
  rw [len]
  refine ⟨R,N,top.trans clock,?_,prices.trans price,head,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (v.reg 142) (word b 5)) (t.reg 91)=_
    rw [C,cols,wAdd,wAdd]
    rfl
  · change Bin.eval .add (Bin.eval .add (v.reg 100) (t.reg 91)) (t.reg 91)=_
    rw [head,cols,wAdd,wAdd]
    congr 1
    simp [Atlas.sources,SlotsInit.index,Seed.cols]
    omega
  · have fit := base.fit.trans_lt base.limit
    have cap : keybase r n<2^b := by omega
    have low : n+r+(n+r) ≤ keybase r n := by unfold keybase First.layout;dsimp;omega
    change Bin.eval .sub (v.reg 230) (Bin.eval .add (v.reg 140) (v.reg 140))=_
    rw [prices,price,N,wAdd,wSub cap low]
    congr 1
    unfold keybase First.layout
    dsimp;omega

end WMI.PivotCache.Rebase.Register.Generic
