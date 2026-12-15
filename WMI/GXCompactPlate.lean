import WMI.GXCompactResume

/-! # The live compact slot arrays supply the complete price dictionary -/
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

open WMI.GX.Net.Physical WMI.GX.Net.Physical.Book.Link.Build.Atlas

theorem freeIndex {a' : E} (lab : ((List.ofFn σ.symm)[j]?)=some a') : (σ a').val=j := by
  have lt : j<(List.ofFn σ.symm).length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at lab
    contradiction
  rw [List.getElem?_eq_getElem lt,List.getElem_ofFn,Option.some.injEq] at lab
  rw [←lab,Equiv.apply_symm_apply]

theorem baseSlot (present : TwinDual.Present P Z B s H hb) (maps : Twin.Aligned π σ σ B u) (side : Bool) (j : Fin r) :
    s.mem (word b (WMI.PivotCache.SlotsInit.index side r n+j.val)) = word b (u.p.tag (Plate.rowTag u side j)) := by
  have img := ((present.one side).labels).fwd (.inl j)
  change s.mem (word b (WMI.PivotCache.SlotsInit.index side r n+j.val)) = word b ((B.layout side).basic j).val at img
  rw [img,maps.tags]
  cases side
  · rw [maps.left.basic,u.q.grid.left];rfl
  · rw [maps.right.basic,u.q.grid.right];rfl

theorem fullTable (cache : TwinDual.Present P Z B s H hb) (maps : Twin.Aligned π σ σ B u)
    (lab : u.q.labels = List.ofFn σ.symm) (fit : Seed.cols r n < 2^b)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) :
    Atlas.Present s (tags (u.book nd space) u.p) r (sources r n) := by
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
    have hi : (book.side side).basic l = Plate.rowTag u side l := by
      cases side
      · exact congrFun u.q.grid.left l
      · exact congrFun u.q.grid.right l
    change u.p.tag ((book.side side).basic l) < _ ∧
      s.mem (word b (SlotsInit.index side r n+j)) = word b (u.p.tag ((book.side side).basic l))
    rw [hi]
    exact ⟨by rw [maps.tags];exact (Fin.isLt _).trans fit,baseSlot cache maps side l⟩
  · change ((u.q.labels.map (fun t => (side,(book.side side).free t))).map
      (fun v => u.p.tag v.2))[j]? = some x at hx
    rw [List.getElem?_map,List.getElem?_map,lab] at hx
    cases he : (List.ofFn σ.symm)[j]? with
    | none => rw [he] at hx;contradiction
    | some z =>
      rw [he,Option.map_some,Option.map_some,Option.some.injEq] at hx
      subst x
      change u.p.tag ((book.side side).free z) < _ ∧
        s.mem (word b (SlotsInit.index side r n+r+j)) = word b (u.p.tag ((book.side side).free z))
      rw [maps.tags]
      refine ⟨(Fin.isLt _).trans fit,?_⟩
      have img := ((cache.one side).labels).fwd (.inr (σ z))
      change s.mem (word b (SlotsInit.index side r n+(r+(σ z).val))) =
        word b ((B.layout side).free (σ z)).val at img
      rw [freeIndex he,←Nat.add_assoc] at img
      rw [img]
      cases side
      · rw [maps.left.free];rfl
      · rw [maps.right.free];rfl


variable [DecidableEq E]

theorem plate (J : TwinDual.Present P Z B s H hb) (O : Twin.Aligned π σ σ B u)
    (lab : u.q.labels = List.ofFn σ.symm)
    (aligned : Edit.Aligned u.p u.q.labels) (after : Edit.After u s (keybase r n) es f)
    (clean : ∀ side l, Clean b r (Plate.costAt u es side l))
    (low : SlotsInit.stop r n≤p) (high : p<2^b) :
    Plate.Base u s (keybase r n) p es f (Atlas.sources r n) := by
  have hr := J.room.old.pos
  have price := tape_low r n
  unfold SlotsInit.stop Seed.cols at low
  refine ⟨hr,aligned,after,?_,high,clean,?_,?_⟩
  · rw [lab,List.length_ofFn];omega
  · intro side
    rw [lab,List.length_ofFn]
    unfold Atlas.sources SlotsInit.index Seed.cols
    split <;> omega
  · intro nd space
    exact fullTable J O lab (by unfold Seed.cols;omega) nd space

end WMI.PivotCache.Rebase.Register.Generic
