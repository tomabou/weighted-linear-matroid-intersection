import WMI.PivotRegisterFrame

/-!
# Boot and restart at the same live interface

This command is run once after a fresh physical activation. It does not
receive any register arguments apart from the fixed contents of the
first two memory words; the restart case also reads the retained
deficit. No mask or cursor rebuild is performed on a successful path.
-/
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

def fresh (j y Q : ℕ) (mode : Mode) :=
  Cmd.seq (Register.code j y Q mode) ResetMask.code

theorem reset {mode : Mode} (ha : A.admissible d) (E : Place P Z H b y)
    (I : Present P Z B s H hb) (sl : B.slack)
    (O : Official B u) (U : Stamp u)
    (keys : Edit.Initial u s (keybase r n) f)
    (digit : Twin.Spill.Parked s P.reserve n (word b i))
    (mask : u.q.mask=u.p.freshMask u.q.labels) (cut : u.q.cut=0)
    (init : StateIn s r n u.state.deficit 0 u.q.top (P.cell n) mode) (j : ℕ) :
    ∃ t, Exec (fresh P.reserve y j mode) s
        (cost P.reserve y j mode + ResetMask.length r (n+r)) t ∧
      Ready P Z H hb y j u B t ∧
      (∀ x : Word b, x.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤x.val → t.mem x=s.mem x) := by
  obtain ⟨v,go,V,F⟩ := Register.exec (j:=P.reserve) init y j
  change StateOut v r n u.state.deficit 0 u.q.top (P.cell n) (ptr y n) (ptr j n) at V
  change ∀ x : Word b, x≠word b (P.cell n+4) → v.mem x=s.mem x at F
  have eq (x : Word b) (h : x.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤x.val) :
      v.mem x=s.mem x := by
    apply F x
    intro e
    have hv := congrArg Fin.val e
    rw [word_exact (show P.cell n+4<2^b by have := E.fit;have := E.array;omega)] at hv
    omega
  have W := keep_below (t:=v) I (fun x hx => eq x (.inl (by have := E.order;omega)))
  obtain ⟨t,run,mark,out,fr⟩ := ResetMask.fresh V O (W.one false).labels mask
    (official ha O U).normal (by rw [U.labels,Solver.length])
    (I.room.slots_low.trans E.order) (by have := E.fit;have := E.array;omega)
  have mem (x : Word b) (h : x.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤x.val) :
      t.mem x=s.mem x := (fr _ (by omega)).trans (eq x h)
  refine ⟨t,.seq go run,?_,mem⟩
  exact recovered ha E I sl O U keys digit out mark cut u.q.cursor_zero (Nat.zero_le _)
    (fun x h => mem x (.inl (by omega)))

theorem boot (ha : A.admissible d) (E : Place P Z H b y)
    (I : Present P Z B s H hb) (sl : B.slack)
    (O : Official B (initial m)) (active : Active m)
    (keys : Edit.Initial (initial m) s (keybase r n) f)
    (digit : Twin.Spill.Parked s P.reserve n (word b i)) (j : ℕ) :
    ∃ t, Exec (fresh P.reserve y j .boot) s
        (cost P.reserve y j .boot + ResetMask.length r (n+r)) t ∧
      Ready P Z H hb y j (initial m) B t ∧
      (∀ x : Word b, x.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤x.val → t.mem x=s.mem x) := by
  apply reset ha E I sl O (Stamp.begin active ha.1) keys digit rfl rfl
  exact ⟨I.rows,I.cols,(round m).initial_deficit,rfl,rfl⟩

variable [DecidableEq F]

theorem miss (ha : A.admissible d) (E : Place P Z H b y)
    (I : Present P Z B s H hb) (sl : B.slack)
    (O : Official B z) (U : Stamp u) (cut : u.q.cut=0)
    (step : u.Restart z cap es)
    (keys : Edit.Initial z s (keybase r n) f)
    (digit : Twin.Spill.Parked s P.reserve n (word b i))
    (old : s.mem (word b (P.cell n+4))=word b u.state.deficit) (j : ℕ) :
    ∃ t, Exec (fresh P.reserve y j .miss) s
        (cost P.reserve y j .miss + ResetMask.length r (n+r)) t ∧
      Ready P Z H hb y j z B t ∧
      (∀ x : Word b, x.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤x.val → t.mem x=s.mem x) := by
  have clock := U.dark step
  obtain ⟨_,_,_,_,_,_,_,same,_,_,_,_,_,_,hl,_,_,next,top,_,_,mask⟩ := step
  refine reset (mode:=.miss) ha E I sl O clock keys digit (by rw [hl,mask]) (next.trans cut)
    ⟨I.rows,I.cols,?_,rfl,?_⟩ j
  · rw [same];exact old
  · rw [top,U.labels,Solver.length]

end WMI.PivotCache.Rebase.Register
