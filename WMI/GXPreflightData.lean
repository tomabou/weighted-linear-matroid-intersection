import WMI.GXCompactPage
import WMI.SearchCutoffCanonical
import WMI.SearchStripeSlots

/-! # Trial-local endpoint tape recovered from live permanent memory -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

def value (u : Stage c E E) (x : Bool) : GX.Net.Labels E r :=
  if x then u.y else u.x

/-- The same proof accepts full and compact pages, with no restriction on
the names of the retained endpoints. -/
structure Stored (u : Stage c E E) (B : Twin.Book F r n) (s : State b)
    (f : V E r → Bool) : Prop where
  pos : 0<r
  rows : s.mem (word b 0)=word b r
  cols : s.mem (word b 1)=word b n
  labels : u.q.labels.length=n+r
  aligned : Edit.Aligned u.p u.q.labels
  clock : u.ClockEnvelope u.q.labels.length
  keys : Edit.Initial u s (keybase r n) f
  clean : ∀ side l, Clean b r (value u side l)
  basic : ∀ x j, ((B.layout x).labels (.inl j)).val=u.p.tag (Plate.rowTag u x j)
  slots : ∀ x, PivotCache.Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels

theorem stored [DecidableEq E]
    (U : Generic.Page P H hb π σ perm ℓ y j f u B s)
    (R : Range r N d b) (L : ℓ+1≤lengthBits r N d) : Stored u B s f := by
  have A := U.live.axes
  have hr := A.room.old.pos
  refine ⟨hr,A.rows,A.cols,U.stamp.length,U.stamp.aligned,U.stamp.enclosed,U.keys,?_,?_,
    fun x => (A.one x).labels⟩
  · intro x l
    have h := U.stamp.clean (es:=[]) R L hr x l
    cases l <;> cases x <;> simpa [value,Plate.costAt,editedLeft,editedRight] using h
  · intro x i
    rw [U.aligned.tags]
    change ((B.layout x).basic i).val=_
    cases x
    · rw [U.aligned.left.basic,u.q.grid.left];rfl
    · rw [U.aligned.right.basic,u.q.grid.right];rfl

theorem Stored.keep (U : Stored u B s f) (fit : SlotsInit.stop r n<2^b)
    (fr : ∀ x : Word b, x.val<SlotsInit.stop r n → t.mem x=s.mem x) : Stored u B t f := by
  have low := tape_low r n
  have high : Seed.limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have hr := U.pos
  have hdr : 1<keybase r n := by unfold keybase First.layout;dsimp;omega
  refine ⟨U.pos,(fr _ (by rw [word_exact (by omega)];omega)).trans U.rows,
    (fr _ (by rw [word_exact (by omega)];omega)).trans U.cols,U.labels,U.aligned,U.clock,
    ?_,U.clean,U.basic,?_⟩
  · apply Emit.Old.keep U.keys
    · rw [List.length_map,Physical.Book.Link.size,U.labels];omega
    intro x _ hx
    rw [List.length_map,Physical.Book.Link.size,U.labels] at hx
    exact fr x (by omega)
  · intro x
    have I := U.slots x
    have lim := (SlotsInit.bounds x r n).2
    have hi : SlotsInit.inv x r n+Seed.cols r n≤SlotsInit.stop r n := by unfold SlotsInit.inv;omega
    have above := I.bound.lo
    refine ⟨I.bound,fun i => ?_,fun i => ?_⟩
    · have := PivotCache.Labels.slot_lt i
      rw [fr _ (by rw [word_exact (by omega)];omega)]
      exact I.fwd i
    · have := ((B.layout x).labels i).isLt
      rw [fr _ (by rw [word_exact (by omega)];omega)]
      exact I.inv i

def es (u : Stage c E E) (f : V E r → Bool) :=
  Cuts.entries u.p u.q.labels u.x u.y f (fun _ => 0)

theorem Stored.length (U : Stored u B s f) : (es u f).length=2*Seed.cols r n := by
  rw [es,Cuts.entries_length _ _ _ _ _ _ U.labels]


theorem Stored.small (U : Stored u B s f) : Rank.Small (es u f) := by
  have raw := Stage.radix_range (w:=u.q.labels.length) (D:=0) U.pos (by omega)
  have lim := U.clock.bound
  have len : (es u f).length=2*(u.q.labels.length+r) := by
    unfold es Cuts.entries;rw [List.length_map,Physical.Book.Link.size]
  intro j
  let xs := ordered u.p u.q.labels
  have hi : j.val<xs.length := by
    simpa [xs,es,Cuts.entries] using j.isLt
  let z := xs[j.val]
  have rank : Rank.rawAt (es u f) j=u.p.t z.1 (u.p.tag z.2) := by
    change (xs.map (record u.p u.x u.y f (fun _ => 0)))[j.val].key.t=_
    rw [List.getElem_map]
    rfl
  rw [rank,len]
  have := u.bound z.1 z.2
  omega

end WMI.PivotCache.Rebase.Register.Preflight
