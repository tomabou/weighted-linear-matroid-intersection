import WMI.PivotRegisterHit
import WMI.PivotTwinDualTrial

/-!
# Compiled successful branch of a live epoch

The same fixed program issues the search, restores the journal, applies
mask changes, parses the response, updates the two views of both matrices,
writes the signed edits and prepares the next epoch. The miss branch is
a separate command at the same nonzero hardware flag. Neither its code
nor an event count is selected based on mathematical success.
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

open WMI.Search.Cut
theorem Ready.live (W : Ready P Z H hb y j u B s) :
    Source P u s (s.reg 141).val (ptr y n) (ptr j n) := by
  obtain ⟨lo,U⟩ := W.port
  have bound : lo≤r := U.fit.inside
  have := W.position.fit
  rw [U.pins.args.low, word_exact (by dsimp;omega)]
  exact U

variable [DecidableEq F] {dark : Cmd}

def body (P : Engines e η g h) (kd y j : ℕ) (probe dark : Cmd) :=
  Cmd.seq (period P kd probe) (.branch 170 dark (winning P.reserve y j))

def hitFee (D : Delivery (n:=n) P probe s u) (y j : ℕ) :=
  parserFee D + 2 + P.reserve + 67 + 53*(answer (u.liveEntry D.lo).tape).length +
    cost P.reserve y j .win

omit [DecidableEq F] in
theorem period_text (text : (body P kd y j probe dark).span<2^b) :
    (period P kd probe).span<2^b := by
  simp only [body,Cmd.span] at text
  omega

theorem advance (ha : A.admissible d) (width : Range r n d b) (active : Active m)
    (W : Ready P Z H hb y j u B s) (fits : P.Fits n b)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H) (hit : u.Commit z cap es)
    (addr : Z.keys=Bank.ptr kd n) (text : (body P kd y j probe dark).span<2^b) :
    let l := Stage.Receipt.left (u,cap,es)
    let w := Stage.Receipt.right (u,cap,es)
    ∃ T v ops moves,
      Exec (body P kd y j probe dark) s (ops+moves) v ∧
      RAM.run (compile (body P kd y j probe dark)) (ops+moves+1) (word b 0) s=some v ∧
      ops≤hitFee D y j ∧
      Replay P finSumFinEquiv finSumFinEquiv Z H kd B l w T moves ∧
      ((moves+1:ℕ):ℝ)≤budget P B r n H kd l.length ∧
      Ready P Z H hb y j z T v ∧
      (v.reg 141).val=u.q.nextCursor D.lo (answer (u.liveEntry D.lo).tape) ∧
      D.lo<(v.reg 141).val ∧ (v.reg 141).val≤r ∧
      (∀ x, quantity x (u.liveEntry D.lo).tape + z.potential (v.reg 141).val x≤u.potential D.lo x) ∧
      (∀ x : Word b, x.val<keybase r n ∨ (keybase r n+8*(n+r+r)≤x.val ∧ x.val<Seed.limit r n) ∨
        (stop Z q H≤x.val ∧ x.val≤P.cell n) →
        v.mem x=s.mem x) := by
  intro l w
  obtain ⟨_,port⟩ := W.port
  obtain ⟨T,t,ops,moves,go,_,paid,replay,meter,I,sl,O,K,U,flag,next,progress,within,cur,dec,fr⟩ :=
    period_hit W.packed fits W.slack W.aligned D S port.image hit addr (period_text text)
  obtain ⟨v,k,finish,pay,V,same,keep⟩ :=
    continued ha width active W D S hit I sl O K U within cur fr
  have run : Exec (body P kd y j probe dark) s (ops+(1+k)+moves) v := by
    rw [show ops+(1+k)+moves=ops+moves+(1+k) by omega]
    exact .seq go (.no flag finish)
  refine ⟨T,v,_,_,run,run.run_compile text,?_,replay,meter,V,same.trans next,
    by rwa [same],by rwa [same],by rwa [same],?_⟩
  · unfold hitFee
    omega
  · have bot : Seed.limit r n≤stop Z q H := (Nat.le_add_right _ _).trans I.room.slots_low
    have low := S.below
    have lim := tape_low r n
    intro x hx
    apply (keep x (by omega)).trans
    have hi := S.marks
    unfold maskStart at hi
    rcases hx with h|h|h
    · exact fr.1 x (by omega)
    · exact fr.1 x h.2
    · exact fr.2 x h.1 (by omega) (.inl h.2) (.inl (by unfold maskStart;omega))

end WMI.PivotCache.Rebase.Register
