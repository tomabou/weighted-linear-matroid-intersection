import WMI.PivotAxisPause
/-! # Numerical replay with a frozen target order on both sides -/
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


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

noncomputable def unitFee (P : Engines e η g h) (r n H : ℕ) :=
  (unit P r n H 8:ℝ)+(VBank.upkeep P r n+ReverseMirror.Place.syncFee P r)

noncomputable def fullFee (P : Engines e η g h) (r n H : ℕ) :=
  dues P r n H false+dues P r n H true +
    ReverseMirror.rebuildFee q h r (Seed.cols r n) H

theorem Clients.advanced (D : Clients G C hb y j K R)
    (L : Live G orig (VBank.Z P r n H perm) hb y j u B s)
    (I : Aligned P u B s hb perm) (count : ∀ x, liveCount B x=k)
    (hit : u.Commit z cap es) :
    let m₀ := (Stage.Receipt.left (u,cap,es)).length
    ∃ T v a, Exec (pass C P y j) s a v ∧
      Live G orig (VBank.Z P r n H perm) hb y j z T v ∧
      Aligned P z T v hb perm ∧
      (∀ x, liveCount T x=(k+m₀)%blockSize r) ∧
      (∀ x, quantity x (u.liveEntry (s.reg 141).val).tape +
        z.potential (v.reg 141).val x ≤ u.potential (s.reg 141).val x) ∧
      (∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x) ∧
      ((a+2:ℕ):ℝ) ≤ (weight P y j K u (s.reg 141).val + 2) +
        (m₀:ℝ)*unitFee P r n H + ((k+m₀)/blockSize r:ℕ)*fullFee P r n H := by
  intro m₀
  have hi := L.ready.position.fit
  have bound := L.ready.position.array
  obtain ⟨packet,span,cursor,price,_⟩ :=
    lifted_offer L.ready L.keys (D.job L I (by have := hit.same_delta;omega)) hit.1
  obtain ⟨_,port⟩ := L.ready.port
  obtain ⟨θ,mir,order⟩ := I.body
  obtain ⟨T,t,ops,moves,go,_,paid,meter,I',sl,O,J,U,flag,_,_,within,cur,dec,fr,
    _,_,_,_,_,_,_,_,_,ct⟩ :=
    ReverseMirror.Place.period_hit_metered mir D.width L.ready.slack L.ready.aligned packet span
      port.image hit D.spatial.lanes (by omega) D.text₀
  have ht := ReverseMirror.Place.top_cell P mir.primal.axes.room.old
  obtain ⟨v,l,finish,pay,W,reg,keep⟩ := Axis.continued D.input D.bounds D.phase
    L.ready packet span hit I'.primal.axes sl O J U within cur fr ht
  have lim := tape_low r n
  have cap : Seed.limit r n ≤ stop (VBank.Z P r n H perm) q H :=
    (Nat.le_add_right _ _).trans mir.primal.axes.room.slots_low

  have rev := ReverseMirror.Place.reverse_before mir.primal.axes.room D.spatial.lanes
  have hi4 : ReverseMirror.Place.start P n ≤ ReverseMirror.Place.top P n := by
    unfold ReverseMirror.Place.start ReverseMirror.Place.top PlaceFixed.slabBase;omega
  have same (x : Word b) (h : x.val<keybase r n) : v.mem x=s.mem x :=
    (keep x (.inl h)).trans (fr.1 _ (by omega))
  have low : P.cell n+5+(n+r+r)≤packet.first := span.marks
  have upper (x : Word b) (a : ReverseMirror.Place.top P n ≤ x.val) (c : x.val≤P.cell n) :
      v.mem x=s.mem x :=
    (keep x (.inr (by omega))).trans (fr.2 x a (by omega) (.inl c)
      (.inl (by unfold maskStart;omega)))
  have block := ReverseMirror.Place.carry I' sl D.spatial.lanes (by omega) W.packed
    (fun x a c => keep x (.inr (by omega)))
  rw [cursor] at dec
  refine ⟨T,v,_,Exec.seq go (.no flag finish),
    ⟨W,data_keep L.data (W.position.low W.packed) same,
      L.pins.move (fun x a c => upper x (by omega) c) (by omega),L.keys,L.gap,
      D.untouched (G.hit L.directory hit) (fun x a c => upper x a (by omega))⟩,
    ⟨θ,block,order.commit hit D.input.1⟩,fun x => by rw [ct,count],by rw [reg];exact dec,same,?_⟩
  have charge : ops+1+l ≤ hitFee packet y j := by unfold hitFee;omega
  have x := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.add_le_add_right charge 2)).trans price
  unfold TwinDual.budget at meter
  rw [count,count] at meter
  unfold weight fullFee unitFee m₀
  push_cast at x meter ⊢
  linarith only [x,meter]

end Axis
end WMI.PivotCache.Rebase.Register
