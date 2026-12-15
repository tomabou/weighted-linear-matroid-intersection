import WMI.GXCompactMiss
import WMI.CostReducedBankPlate

/-! # Rank and price safety at every compact refresh -/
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

open WMI.Search.Cut
set_option maxHeartbeats 1400000
variable {N ℓ cut : ℕ}

/-- A local invariant for either transition.  The two units per shift
also cover a miss even before its subsequent augmentation is charged.
Tighter terminal bounds use the paired journey separately. -/
structure Stamp (σ : E ≃ Fin (n+r)) (ℓ : ℕ) (u : Stage c E E) : Prop where
  labels : u.q.labels = List.ofFn σ.symm
  clock : u.ClockEnvelope (n+r)
  aligned : Edit.Aligned u.p u.q.labels
  small : u.Small (2*envelope r ℓ+1+2*(r-u.state.deficit)+2*u.delta)
  delta : u.delta ≤ 5*r


theorem Stamp.paid (U : Stamp σ ℓ u) (hr : 0<r) : u.Small (2*envelope r (ℓ+1)) := by
  rw [←envelope_step]
  exact U.small.mono (by have := U.delta;omega)

theorem Stamp.length (U : Stamp σ ℓ u) : u.q.labels.length=n+r := by
  rw [U.labels,List.length_ofFn]

theorem Stamp.enclosed (U : Stamp σ ℓ u) : u.ClockEnvelope u.q.labels.length :=
  U.length.symm ▸ U.clock

variable [DecidableEq E] [DecidableEq F] [Fintype E]

omit [Fintype E] [DecidableEq F] in
theorem Stamp.boot (hl : ∀ e, e ∈ List.ofFn σ.symm)
    (H : ∀ j, (c.u j).natAbs ≤ envelope r ℓ ∧ (c.v j).natAbs ≤ envelope r ℓ) (hr : 0<r) :
    Stamp σ ℓ (Priority.boot c hl cut) := by
  let a := Priority.boot c hl cut
  have T := Stage.boot_envelope (c:=c) hl cut (fun e => (H e).1) (fun e => (H e).2)
  have defic : a.state.deficit=r := c.initial_deficit
  have init : a.delta=0 := rfl
  refine ⟨rfl,Stage.boot_clock _ _ (by simp) hr,Edit.aligned_first r hl
    (List.nodup_ofFn.mpr σ.symm.injective),T.1.mono ?_,init.le.trans (Nat.zero_le _)⟩
  change 2*envelope r ℓ+1+3*(r-a.state.deficit)+a.delta ≤ 2*envelope r ℓ+1+2*(r-a.state.deficit)+2*a.delta
  omega

omit [Fintype E] in
theorem Stamp.hit (H : Stamp σ ℓ u) (hr : 0<r) (step : u.Commit z cap es) : Stamp σ ℓ z := by
  have labs : z.q.labels = u.q.labels := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,_⟩ := step
    exact hl
  obtain ⟨defic,δ⟩ := step.same_delta
  have d := H.clock.2.1
  have h := H.delta
  exact ⟨labs.trans H.labels,step.top_bound H.clock hr,H.aligned.commit step,
    (step.small H.small).mono (by omega),by omega⟩

theorem Stamp.dark (H : Stamp σ ℓ u) (step : u.Restart z cap es) : Stamp σ ℓ z := by
  obtain ⟨hs,δ,labels⟩ := step.effects
  have defic : z.state.deficit=u.state.deficit := congrArg Boundary.deficit hs
  have pos : 0<z.state.deficit := by
    by_contra! h
    have h₀ : u.state.deficit=0 := by omega
    obtain ⟨_,_,_,_,_,⟨j,_,hj,_⟩,_⟩ := step
    rw [Boundary.right_extract h₀] at hj
    cases hj
  have hb := (Nat.le_mul_of_pos_left (z.delta+1) pos).trans z.q.hp.budget
  exact ⟨labels.trans H.labels,step.top_bound H.clock,H.aligned.restart step,
    (step.small H.small).mono (by omega),by omega⟩

omit [Fintype E] in
theorem Stamp.safe (U : Stamp σ ℓ u) (hr : 0<r) (hn : r≤n)
    (width : ptr (P.tier (q+25)) n < 2^b) (run : u.dispatch=some (cap,es)) :
    2*(u.q.top+es.length+1)+1<2^b :=
  (Stage.native_priority hr hn le_rfl (by unfold Engines.tier Bank.next;omega) width U.clock run).1

omit [Fintype E] [DecidableEq F] in
theorem Stamp.clean (U : Stamp σ ℓ u) (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (hr : 0<r) : ∀ side l, Clean b r (Plate.costAt u es side l) := by
  intro side l
  have bound := R.price L
  have rdx := (Lane.radix_size r).2
  have H := U.paid hr
  have hx := (Stage.editedLeft_le (p:=u.p) (es:=es) (s:=u.state) u.x l).trans
    (Nat.add_le_add_right (H l).1 1)
  have hy := (Stage.editedRight_le (p:=u.p) (es:=es) (s:=u.state) u.y l).trans
    (Nat.add_le_add_right (H l).2 1)
  rw [←envelope_step] at bound hx hy
  cases side <;> simp only [Clean,Plate.costAt,Bool.false_eq_true,ite_false,ite_true] <;> omega

omit [Fintype E] [DecidableEq F] in
theorem Stamp.room (U : Stamp σ ℓ u) (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (hr : 0<r) (weights : ∀ i, (c.w i).natAbs ≤ First.top r N d) (l : E) (bit : Bool) :
    5*r+1+(Mate.distance c (Plate.costAt u es false)
      (Plate.costAt u es true) l bit).toNat < 2^b := by
  have wt := weights l
  have px := R.price L
  rw [←envelope_step] at px
  have h := R.top
  have delta := U.delta
  obtain ⟨sx,sy⟩ := U.small (.inl l)
  have hx := Stage.editedLeft_le (s:=u.state) (p:=u.p) (es:=es) u.x (.inl l)
  have hy := Stage.editedRight_le (s:=u.state) (p:=u.p) (es:=es) u.y (.inl l)
  simp only [Mate.distance,Plate.costAt,Bool.false_eq_true,ite_false,ite_true,Bits.Mate.len]
  omega

end WMI.PivotCache.Rebase.Register.Generic
