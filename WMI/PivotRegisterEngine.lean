import WMI.PivotRegisterRates
import WMI.GXBilled

/-!
# Activation and all epochs of a digit as one command

The terminal semantic matching and the instruction charge refer to the
same `Journey`. No path, cap, transcript, or final-book advice is a
machine input. `Services` is still required for the local requests.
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

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}

variable {ρ σ : ℝ}

def solve (C : Calls) (P : Engines e η g h) (y j : ℕ) :=
  Cmd.seq (activate P y j .boot) (loopCode C P y j)

/-- Terminal physical state, before exporting its label arrays.
Numerical banks are still in the *last* Step's column order. -/
structure Result (P : Engines e η g h) (orig : State b) (hb : 2^H≤b)
    (W : Twin.Book F r n) (out : Shift r n) (v : State b) (round : Round m) : Prop where
  exit : ∃ z : Solver.Phase m, ∃ full : z.state.deficit=0,
    Exit P orig (PlaceFixed.layout P r n H out) hb z W v ∧
    round.finish=Solver.close m z full
  scalar : Scalar v round.finish
  active : Active round.finish
  space : Rebase.Room b i round.finish
  maps : Rebase.Export.Maps W round.finish

set_option maxHeartbeats 900000 in
theorem Services.digit (D : Services G C hb y j K R)
    (V : Rates P r n H y j K R ρ σ)
    (start : Forward G orig hb (Rebase.initial m) B perm s)
    (counter : orig.reg 190=word b i) :
    ∃ W out v ticks, ∃ rd : Round m,
      Exec (solve C P y j) s ticks v ∧
      Result P orig hb W out v rd ∧
      ((ticks+1:ℕ):ℝ)+2*(σ*heavy r n ρ) ≤ 68*L r*σ*ledger rd.buffers ρ ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  obtain ⟨t,l,startRun,hcost,X,kept⟩ := install D.input D.phase D.spatial start counter j
  obtain ⟨tape,z,path,_,_,full,_⟩ := WMI.GX.Net.Priority.digit (round m) Solver.cover 0 D.input.1
  obtain ⟨W,out,v,ticks,run,_,post,bill,low⟩ := D.invoiced X start.empty path
  obtain ⟨invoice,paid⟩ := path.invoice D.input.1 (Nat.le_add_left r n) Solver.length full
    (Stage.Debit.canonical D.input.1)
  let rd : Round m := ⟨invoice.steps,invoice.paths,invoice.aligned,invoice.buffers⟩
  have finish : rd.finish=Solver.close m z full := Solver.endpoint paid
  have active := post.current.advance D.input.1 D.phase full
  refine ⟨W,out,v,l+ticks,rd,.seq startRun run,⟨⟨z,full,post,finish⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [finish]
    exact post.sheet.close full
  · rwa [finish]
  · rw [finish]
    exact active.room D.input D.bounds
  · rw [finish]
    exact Rebase.Export.maps full post.map
  · have c : (l:ℝ) ≤ σ*heavy r n ρ := le_trans (by exact_mod_cast (Nat.le_of_succ_le hcost)) V.boot
    refine le_trans ?_ (V.tariff rd.paths rd.buffers)
    push_cast at bill ⊢
    linarith only [bill,c]
  · intro x hx
    exact (low x hx).trans (kept x (hx.trans_le ((Nat.le_add_right _ _).trans
      ((tape_low r n).trans (Nat.le_add_right _ _)))))

end WMI.PivotCache.Rebase.Register
