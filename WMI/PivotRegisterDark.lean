import WMI.PivotRegisterService

/-! # Reopening after an exhausted epoch: the nonzero hardware branch -/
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

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n}

set_option maxHeartbeats 1200000 in
theorem Services.depleted (D : Services G C hb y j K R) (L : Live G orig Z hb y j u B s)
    (step : u.Restart z cap es) (pos : 0<u.state.deficit) :
    ∃ T perm v k,
      Exec (lap C P y j) s k v ∧
      ((k+2:ℕ):ℝ) ≤ weight P y j K u (s.reg 141).val + fixedFee P r n H y j R ∧
      T.Empty ∧ Live G orig (PlaceFixed.layout P r n H perm) hb y j z T v ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  have hi := L.ready.position.fit
  have bound := L.ready.position.array
  obtain ⟨packet,span,cursor,_,price⟩ := offer L.ready L.keys (D.job L pos) step.1
  obtain ⟨t,w,a,k,run,failed,edit,tax,post,kept⟩ :=
    pause D.input D.bounds D.phase L.ready L.data D.width packet span step L.keys
      (period_text (dark:=(C.paired P).failure P.reserve y j) D.small)
  obtain ⟨v,rack,mem,tagged⟩ := post.jump
  have gap := L.gap
  have unchanged (x : Word b) (l : stop Z q H≤x.val) (h : x.val≤P.cell n) : v.mem x=s.mem x :=
    (congrFun mem x).trans (kept x (.inr (.inr ⟨l,h⟩)))
  have org := L.pins.move (v:=v) (fun x l w => unchanged x (by omega) w) (by omega)
  have dir := G.read (after:=v.mem) L.directory (fun x l w => unchanged x l (by omega))
  obtain ⟨T,perm,o,k₁,fix,fee,S,old,raw⟩ := D.sort step L.ready.phase tagged dir org
  have digit : orig.reg 190=word b i := L.pins.1.symm.trans L.ready.digit
  obtain ⟨u',k₂,act,paid,ready,low⟩ :=
    again D.input D.spatial S digit L.ready.phase L.ready.live.cut step (old.trans tagged.old) j
  let count := a+(1+(k+(P.reserve+50+((k₁+k₂))))+1)
  have ex : Exec (lap C P y j) s count u' := by
    cases act with
    | seq cold put =>
      unfold count
      rw [← Nat.add_assoc k₁]
      exact .seq run (.yes failed (.seq edit (.seq rack (.seq (.seq fix cold) put))))
  refine ⟨T,perm,u',count,ex,?_,S.empty,ready,?_⟩
  · have total := tax.trans price
    have charge := Nat.cast_le (α:=ℝ) |>.mpr paid
    change (↑(k₂+1) : ℝ)≤↑(activateFee P r n H y j .miss) at charge
    unfold count weight fixedFee
    push_cast at total charge ⊢
    linarith only [total,charge,fee]
  · intro x hx
    have key := tape_low r n
    have bot : Seed.limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
    exact (low x (by omega)).trans ((raw x hx).trans
      ((congrFun mem x).trans (kept x (.inl hx))))

end WMI.PivotCache.Rebase.Register
