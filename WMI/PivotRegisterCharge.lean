import WMI.PivotRegisterBurst

/-!
# Closing a numerical Step

The exact chronological replay is collapsed only for the purpose of
charging complete flushes. All the intervening queue-end tests remain
in the instruction count. The final partial flushes are paid once per
Step, including the last Step without an exhausted search.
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

noncomputable def roundsFee (P : Engines e η g h) (r n H y j : ℕ) (K R : ℝ)
    (offset wins count pivots : ℕ) : ℝ :=
  (count:ℝ)*(overhead P.reserve 8 y j r n+1 : ℝ) +
    K*((offset+1:ℝ)*(wins+1:ℝ)+6*r*(1/(offset+1:ℝ))) +
    (pivots:ℝ)*unit P r n H 8 +
    (pivots/blockSize r:ℕ)*(dues P r n H false+dues P r n H true) +
    fixedFee P r n H y j R

omit [DecidableEq F] in
theorem merge_charge (hr : 0<r) (empty : B.Empty)
    (C : Chunks P finSumFinEquiv finSumFinEquiv Z H 8 B T
        (xs.flatMap Stage.Receipt.left) (xs.flatMap Stage.Receipt.right) k xs.length) :
    let p := (xs.flatMap Stage.Receipt.left).length
    (k:ℝ) ≤ xs.length+(p:ℝ)*unit P r n H 8+
      (p/blockSize r:ℕ)*(dues P r n H false+dues P r n H true) := by
  intro p
  obtain ⟨l,replay,count⟩ := C.shared
  have y := replay.quotient hr (Twin.Book.clean empty)
  have a : liveCount B false=0 := empty false
  have c : liveCount B true=0 := empty true
  rw [a,c,Nat.zero_add] at y
  have f : (l:ℝ)+xs.length=(k:ℝ)+1 := by exact_mod_cast count
  dsimp only [p]
  linarith only [f,y]

structure Exit (P : Engines e η g h) (orig : State b) (Z : TwinDual.Layout r n)
    (hb : 2^H≤b) (u : Solver.Phase m) (B : Twin.Book F r n) (s : State b) : Prop where
  packed : Present P Z B s H hb
  map : Official B u
  empty : B.Empty
  pins : Image orig s (P.cell n)
  current : Stamp u
  sheet : Rebase.Sheet u s
  gap : stop Z q H+2≤P.cell n
  tags : Z.keys=ptr 8 n

theorem Services.finish (D : Services G C hb y j K R)
    (L : Live G orig Z hb y j u B s) (empty : B.Empty)
    (seq : Stage.Burst u xs z) (last : z.state.deficit=0) (off : ℕ) :
    ∃ T v ticks,
      Exec (loopCode C P y j) s ticks v ∧ Exit P orig Z hb z T v ∧
      ((ticks+1:ℕ):ℝ) ≤ roundsFee P r n H y j K R off xs.length xs.length
        (xs.flatMap Stage.Receipt.left).length ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  obtain ⟨T,t,m,k,τ,run,S,trace,paid,events,debit,low⟩ := D.burst L seq
  have zero : t.reg 143=word b 0 := by
    rw [←word_round (t.reg 143),S.ready.live.count,last]
  have span : (TwinDual.boundary P 8).span < 2^b := by
    have tx := D.text
    simp only [loopCode,Calls.program,Cmd.span] at tx
    omega
  obtain ⟨v,l,apply,_,fee,I,clear,fr,_⟩ :=
    boundary_exec S.ready.packed D.width S.ready.slack S.keys span
  have final : Exec (loopCode C P y j) s (m+1+l) v := .seq (run.close zero) apply
  have pre : Seed.limit r n≤start g h n false :=
    (Nat.le_add_right _ _).trans (I.room.old.low false)
  have gap := S.gap
  have hi := S.ready.position.fit
  have fit := S.ready.position.array
  have pins := S.pins.move (v:=v) (fun x lo h => fr x (.inr (by omega))) (by omega)
  have eq (x : Word b) (h : x.val<Seed.limit r n) := fr x (.inl (h.trans_le pre))
  obtain ⟨f,keys⟩ := S.ready.initial
  have ww := S.ready.position.low I
  have K₀ := keep_initial S.ready.phase keys ww eq
  have h₀ := tape_low r n
  have VV := data_keep (t:=v) S.data ww (fun x h => eq x (by omega))
  have out : Exit P orig Z hb z T.clear v :=
    ⟨I,S.ready.aligned.clear,clear,pins,S.ready.phase,⟨VV,
      Marks.of_initial D.input S.ready.aligned.clear S.ready.phase K₀⟩,S.gap,S.keys⟩
  refine ⟨T.clear,v,_,final,out,?_,fun x h => (eq x (by omega)).trans (low x h)⟩
  have rank : xs.length≤r := by have := L.ready.phase.clock.2.1;have := seq.effect.1;omega
  have upper (x : Bool) := le_trans (Nat.le_add_right _ _) ((debit x).trans
    (u.potential_bound (s.reg 141).val x))
  have right : Stage.mass true τ≤n+r := by
    have l := upper true;simpa only [ite_true,L.ready.phase.labels,Solver.length] using l
  have bound := roots_le (d:=off) τ u.entry D.input.1 xs.length
    (by have := events.length_eq;omega) rank (upper false) right
  have mass := mul_le_mul_of_nonneg_left bound D.nonneg
  have clock := merge_charge D.input.1 empty trace
  have fixed : boundaryFee P r n H 8≤fixedFee P r n H y j R := by
    unfold fixedFee
    exact le_trans (le_add_of_nonneg_right D.reload) (le_add_of_nonneg_right (by positivity))
  dsimp only at clock
  unfold roundsFee
  push_cast at fee ⊢
  linarith only [fixed,mass,clock,paid,fee]

end WMI.PivotCache.Rebase.Register
