import WMI.PivotRegisterPause

/-! # Restart input registers computed from actual memory and the fixed lease exponent -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.GX.Net.Physical.Book.Link.Build

structure Jumped (P : Engines e η g h) (Z : TwinDual.Layout r n) (H : ℕ) (hb : 2^H≤b)
    (u z : Solver.Phase m) (es : List Event) (B : Twin.Book F r n) (s : State b) : Prop
    extends Paused P Z H hb u z es B s where
  rows : s.reg 102=word b r
  scratch : s.reg 227=word b (space P r n)
  left : s.reg 232=word b (Atlas.sources r n false)
  right : s.reg 233=word b (Atlas.sources r n true)
  weight : s.reg 234=word b (First.layout r n).wt

def adapter : List Op :=
  [.mov 232 100,.alu .add 91 140 102,.alu .add 233 232 91,.alu .add 233 233 91,
   .lit 92 5,.alu .add 227 142 92,.alu .add 227 227 91,
   .alu .add 92 140 140,.alu .sub 234 230 92]

def jump (j : ℕ) := Cmd.seq (Twin.prepare j) (block adapter)

private theorem untouched (run : Exec (Twin.prepare j) s k t) (hd : Header s n)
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

theorem Paused.copy (U : Paused P Z H hb u z es B s) (mem : t.mem=s.mem)
    (time : t.reg 226=s.reg 226) (labels : t.reg 140=word b (n+r)) (price : t.reg 230=s.reg 230)
    (cur : t.reg 141=word b 0) (flag : t.reg 170=s.reg 170) :
    Paused P Z H hb u z es B t := by
  have I := keep_below (t:=t) U.packed (fun _ _ => congrFun mem _)
  obtain ⟨f,R⟩ := U.base
  refine ⟨I,U.empty,U.before,U.after,⟨f,?_⟩,?_,?_,?_,time.trans U.top,labels,price.trans U.prices,
    cur,flag.trans U.flag⟩
  · refine ⟨R.hr,R.align,?_,R.fit,R.limit,R.clean,R.low,?_⟩
    · apply Emit.Old.keep R.after
      · rw [List.length_map,size]
        have := R.fit.trans_lt R.limit;omega
      · intro x _ _;exact congrFun mem x
    · intro nd place a j z he
      have h := R.present nd place a j z he
      rw [← mem] at h
      exact h
  · constructor
    · intro j;rw [mem];exact U.data.obj _
    · intro j;rw [mem];exact U.data.wt _
  · unfold Twin.Spill.Parked;rw [mem];exact U.digit
  · rw [mem];exact U.old

theorem Paused.jump (U : Paused P Z H hb u z es B s) :
    ∃ t, Exec (Register.jump P.reserve) s (P.reserve+50) t ∧ t.mem=s.mem ∧
      Jumped P Z H hb u z es B t := by
  obtain ⟨v,go,mem,V,_,_⟩ := Twin.header_hooks U.packed.rows U.packed.cols P.reserve
  have h := untouched go (show Header s n from U.packed.cols)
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
  have len : adapter.length=9 := rfl
  have cost := Exec.seq go (block_exec adapter v)
  rw [len,show P.reserve+41+9=P.reserve+50 by omega] at cost
  refine ⟨t,cost,mem,U.copy mem top N prices V.low flag,R,?_,head,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (v.reg 142) (word b 5)) (t.reg 91)=_
    rw [C,cols,wAdd,wAdd]
    rfl
  · change Bin.eval .add (Bin.eval .add (v.reg 100) (t.reg 91)) (t.reg 91)=_
    rw [head,cols,wAdd,wAdd]
    congr 1
    simp [Atlas.sources,SlotsInit.index,Seed.cols]
    omega
  · obtain ⟨_,B⟩ := U.base
    have fit := B.fit.trans_lt B.limit
    have cap : keybase r n<2^b := by omega
    have low : n+r+(n+r) ≤ keybase r n := by unfold keybase First.layout;dsimp;omega
    change Bin.eval .sub (v.reg 230) (Bin.eval .add (v.reg 140) (v.reg 140))=_
    rw [prices,U.prices,N,wAdd,wSub cap low]
    congr 1
    unfold keybase First.layout
    dsimp;omega

end WMI.PivotCache.Rebase.Register
