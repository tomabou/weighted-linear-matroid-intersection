import WMI.PivotRegisterLoop
import WMI.CostLiveLedger
import WMI.GXBuffers

/-!
# Aggregate instruction invoice for one installed digit

The same `Stage.Blocks` that generated the loop's physical execution supplies
the debit witnesses here. The zero-change terminal block, protected queue,
and eager versus final refreshes are included in the clock estimate.
-/

namespace WMI.Cost
open Finset
theorem Scale.charge_exhaustion {r w : ℕ} (S : Scale r w) :
    (∑ j ∈ range S.steps, ((j+1:ℝ)*(S.successes j+1:ℝ)+6*r*(1/(j+1:ℝ))))
    ≤ 19*r*logCharge r := by
  have sub : (∑ j ∈ range S.steps, ((j+1:ℝ)*(S.successes j+1:ℝ)+6*r*(1/(j+1:ℝ)))) ≤
      18*r*H S.steps+1 := by
    rw [sum_add_distrib, ← mul_sum, show (∑ j ∈ range S.steps, (1 : ℝ)/(j+1)) = H S.steps by rfl]
    simp only [mul_add, mul_one, sum_add_distrib]
    have he : (∑ j ∈ range S.steps, (j+1 : ℝ)) ≤
        (∑ j ∈ range S.steps, ((j+1 : ℝ)*S.successes j)) + 1 := by exact_mod_cast S.exhaustion_charge
    have hw : (∑ j ∈ range S.steps, (j+1 : ℝ)*S.successes j) =
        (∑ j ∈ range S.steps, (S.deficit j : ℝ)) := by exact_mod_cast S.deficit_weighted
    simp only [sum_add_distrib] at he
    linarith [S.deficit_sum]
  unfold logCharge
  have ha := (H_mono S.steps_linear).trans (H_le_log (Nat.succ_pos r))
  rw [Nat.cast_succ] at ha
  have hp : (1:ℝ) ≤ r := by exact_mod_cast S.rankPos
  have hx : 0 ≤ Real.log (r+1 : ℝ) := Real.log_nonneg (by linarith)
  nlinarith [sub, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
    mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hx]


end WMI.Cost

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


noncomputable def budget (P : Engines e η g h) (r n H y j : ℕ) (K R : ℝ) :=
  3*(r:ℝ)*(overhead P.reserve 8 y j r n+1:ℝ) +
  K*(19*r*logCharge r) +
  12*r*logCharge r*unit P r n H 8 +
  22*Real.sqrt r*logCharge r*(dues P r n H false+dues P r n H true) +
  5*Real.sqrt r*fixedFee P r n H y j R

omit [DecidableEq F] in
theorem dues_nn (P : Engines e η g h) (r n H : ℕ) (x : Bool) :
    0≤dues P r n H x := by
  have hp:=P.pos x
  unfold dues ReverseEager.flushUnit
  positivity

omit [DecidableEq F] in
theorem fixed_nn (P : Engines e η g h) (r n H y j : ℕ) (hR : 0≤R) :
    0≤fixedFee P r n H y j R := by
  have a := dues_nn P r n H false
  have b := dues_nn P r n H true
  unfold fixedFee boundaryFee forceFee
  positivity

abbrev phaseAt (m : Match A d (i+1)) (cut : ℕ) :=
  WMI.GX.Net.Priority.boot (round m) Solver.cover cut

set_option maxHeartbeats 1200000 in
theorem due_le {cut : ℕ} (P : Engines e η g h) (H y j : ℕ)
    (hK : 0≤K) (hR : 0≤R) (hr : 0<r)
    (path : (phaseAt m cut).Journey xs z)
    (steps : Stage.Blocks (phaseAt m cut) xs z k) :
    due P H y j K R steps 0 ≤ budget P r n H y j K R := by
  obtain ⟨paths,_,link⟩ := Stage.Journey.successes path hr steps.finish
  have len : (phaseAt m cut).q.labels.length ≤ n+r := Solver.length.le
  have init : (phaseAt m cut).state.deficit=r := (round m).initial_deficit
  let D : Stage.Debit (round m) (Solver.Ground n r) (Solver.Ground n r) := Stage.Debit.canonical hr
  let st := steps.steps D hr (Nat.le_add_left r n) len init
  let L := path.buffers steps st rfl paths link
  have count : (∑ i ∈ range steps.size, ((steps.epochs i).length:ℝ)) ≤ 3*(r:ℝ) := by
    have eq : (∑ i ∈ range steps.size, (steps.epochs i).length) = st.scale.epochCount :=
      sum_congr rfl fun i hi => (steps.replay_length D len (mem_range.mp hi)).symm
    exact_mod_cast (eq.trans_le st.scale.epoch_bound)
  have piv : (∑ i ∈ range steps.size, (steps.flushLeft i:ℝ)) ≤ 12*r*logCharge r := by
    have le : (∑ i ∈ range steps.size, steps.flushLeft i) ≤ paths.paths.pivots :=
      (sum_le_sum fun i _ => Nat.le_add_right (L.left i) (L.right i)).trans_eq L.split
    refine le_trans ?_ paths.paths.pivots_le
    exact_mod_cast le
  have fl : (∑ i ∈ range steps.size, ((steps.flushLeft i/blockSize r:ℕ):ℝ)) ≤
      22*Real.sqrt r*logCharge r := by
    have le : (∑ i ∈ range steps.size, steps.flushLeft i/blockSize r) ≤ L.flushes :=
      sum_le_sum fun i _ => le_trans (Nat.le_add_right (L.left i/blockSize r) (L.right i/blockSize r))
        (Nat.le_add_right _ 2)
    refine le_trans ?_ L.flush_count
    exact_mod_cast le
  unfold due budget roundsFee
  simp only [Nat.zero_add]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_mul, ← mul_sum, ← sum_mul, ← sum_mul, sum_const, card_range,nsmul_eq_mul]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_right count (by positivity)
  · exact mul_le_mul_of_nonneg_left st.scale.charge_exhaustion hK
  · exact mul_le_mul_of_nonneg_right piv (by positivity)
  · exact mul_le_mul_of_nonneg_right fl (add_nonneg (dues_nn P r n H false) (dues_nn P r n H true))
  · exact mul_le_mul_of_nonneg_right st.scale.steps_sqrt (fixed_nn P r n H y j hR)
theorem Services.invoiced {cut : ℕ} (D : Services G C hb y j K R)
    (L : Live G orig (PlaceFixed.layout P r n H perm) hb y j (phaseAt m cut) B s)
    (empty : B.Empty) (path : (phaseAt m cut).Journey xs z) :
    ∃ W out v ticks,
      Exec (loopCode C P y j) s ticks v ∧
      RAM.run (compile (loopCode C P y j)) (ticks+1) (word b 0) s=some v ∧
      Exit P orig (PlaceFixed.layout P r n H out) hb z W v ∧
      ((ticks+1:ℕ):ℝ) ≤ budget P r n H y j K R ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  obtain ⟨_,steps,W,out,v,ticks,run,flat,done,paid,low⟩ := D.compiled L empty path
  exact ⟨W,out,v,ticks,run,flat,done,paid.trans
    (due_le P H y j D.nonneg D.reload D.input.1 path steps),low⟩

end WMI.PivotCache.Rebase.Register
