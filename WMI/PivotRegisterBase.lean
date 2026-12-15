import WMI.GXPlateFull
import WMI.PivotRegisterBody

/-!
# The physical tag directory at a dual refresh

Neither coordinate permutation in a dual packed bank alters the forward
and inverse tag tapes. Read both directories directly from the live tapes
after the deferred numerical updates have been forced on both sides.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM WMI.Contract WMI.Cost WMI.Cost.Trace WMI.GX.Net.Priority
open WMI.PivotCache

variable {F : Type} [Field F] {r n b q g h d i p : ℕ}
variable {s : State b} {e : F ≃ Fin q} {H : ℕ} {hb : 2^H ≤ b}
variable {A : Problem F r n} {m : Match A d (i+1)} {u : Solver.Phase m}
variable {B : Twin.Book F r n}
variable {nd : u.q.labels.Nodup} {space : Space u.q.labels.length r b}


variable {η : ℝ} {P : Twin.Engines e η g h} {Z : TwinDual.Layout r n}

theorem dual_forward (present : TwinDual.Present P Z B s H hb) (maps : Agrees B u) (side : Bool) (j : Fin r) :
    s.mem (word b (WMI.PivotCache.SlotsInit.index side r n+j.val)) = word b (u.p.tag (basis u side j)) := by
  have img := ((present.one side).labels).fwd (.inl j)
  change s.mem (word b (WMI.PivotCache.SlotsInit.index side r n+j.val)) = word b ((B.layout side).basic j).val at img
  rw [img,maps.tags]
  cases side
  · rw [maps.left.basic,u.q.grid.left];rfl
  · rw [maps.right.basic,u.q.grid.right];rfl

theorem dual_table (cache : TwinDual.Present P Z B s H hb) (maps : Agrees B u)
    (stamp : Rebase.Stamp u) (fit : Seed.cols r n < 2^b)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) :
    Present s (tags (u.book nd space) u.p) r (sources r n) := by
  intro a j x hx
  let book := u.book nd space
  rcases a with ⟨side,free⟩
  cases free
  · change (((List.finRange r).map (fun i => (side,(book.side side).basic i))).map
      (fun v => u.p.tag v.2))[j]? = some x at hx
    rw [List.getElem?_map,List.getElem?_map] at hx
    have hj : j < (List.finRange r).length := by
      by_contra! h;rw [List.getElem?_eq_none h] at hx;contradiction
    rw [List.getElem?_eq_getElem hj,List.getElem_finRange,Option.map_some,
      Option.map_some,Option.some.injEq] at hx
    subst x
    let l : Fin r := ⟨j,by simpa using hj⟩
    have hi : (book.side side).basic l = basis u side l := by
      cases side
      · exact congrFun u.q.grid.left l
      · exact congrFun u.q.grid.right l
    change u.p.tag ((book.side side).basic l) < _ ∧
      s.mem (word b (SlotsInit.index side r n+j)) = word b (u.p.tag ((book.side side).basic l))
    rw [hi]
    exact ⟨by rw [maps.tags];exact (Fin.isLt _).trans fit,dual_forward cache maps side l⟩
  · change ((u.q.labels.map (fun t => (side,(book.side side).free t))).map
      (fun v => u.p.tag v.2))[j]? = some x at hx
    rw [List.getElem?_map,List.getElem?_map,stamp.labels] at hx
    cases he : (Solver.labels n r)[j]? with
    | none => rw [he] at hx;contradiction
    | some z =>
      rw [he,Option.map_some,Option.map_some,Option.some.injEq] at hx
      subst x
      change u.p.tag ((book.side side).free z) < _ ∧
        s.mem (word b (SlotsInit.index side r n+r+j)) = word b (u.p.tag ((book.side side).free z))
      rw [maps.tags]
      refine ⟨(Fin.isLt _).trans fit,?_⟩
      have img := ((cache.one side).labels).fwd (.inr (finSumFinEquiv z))
      change s.mem (word b (SlotsInit.index side r n+(r+(finSumFinEquiv z).val))) =
        word b ((B.layout side).free (finSumFinEquiv z)).val at img
      rw [aligned_free he,←Nat.add_assoc] at img
      rw [img]
      cases side
      · rw [maps.left.free];rfl
      · rw [maps.right.free];rfl

end WMI.GX.Net.Physical.Book.Link.Build.Atlas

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

theorem base (bounds : Range r n d b) (active : Active m) (stamp : Stamp u)
    (J : Present P Z B s H hb) (O : Official B u)
    (aligned : Edit.Aligned u.p u.q.labels) (after : Edit.After u s (keybase r n) es f)
    (low : SlotsInit.stop r n≤p) (high : p<2^b) :
    Plate.Base u s (keybase r n) p es f (Atlas.sources r n) := by
  have hr := J.room.old.pos
  have price := tape_low r n
  unfold SlotsInit.stop Seed.cols at low
  refine ⟨hr,aligned,after,?_,high,fun side l => edited_clean bounds active stamp hr es side l,?_,?_⟩
  · rw [stamp.labels,Solver.length];omega
  · intro side
    rw [stamp.labels,Solver.length]
    unfold Atlas.sources SlotsInit.index Seed.cols
    split <;> omega
  · intro nd space
    exact Atlas.dual_table J O stamp (by unfold Seed.cols;omega) nd space

theorem wages (O : Official B u) (data : Values m s) (l : Solver.Ground n r) :
    s.mem (word b ((First.layout r n).wt+u.p.tag (.inl l)))=Signed.enc b ((round m).w l) := by
  have got : u.p.tag (.inl l)=Prepare.idx l := by rw [O.tags];rfl
  rw [got,←data.wt,Edit.enc_dec]

theorem data_keep (V : Values m s) (fit : Seed.limit r n<2^b)
    (mem : ∀ x : Word b, x.val<keybase r n → t.mem x=s.mem x) :
    Values m t := by
  have h := tape_low r n
  have read (j : ℕ) (hj : j < keybase r n) : t.mem (word b j)=s.mem (word b j) :=
    mem _ (by rw [word_exact (by omega)];exact hj)
  constructor
  · intro l
    have := Cost.Link.label_lt l
    rw [read _ (by unfold keybase First.layout;dsimp;omega)]
    exact V.obj l
  · intro l
    have := Cost.Link.label_lt l
    rw [read _ (by unfold keybase First.layout;dsimp;omega)]
    exact V.wt l

end WMI.PivotCache.Rebase.Register
