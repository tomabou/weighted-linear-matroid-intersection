import WMI.GXPreflightCut
import WMI.GXPreflightQuery

/-! # Basis and tag streams at their live physical endpoints -/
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

variable {start stride : ℕ}

theorem Stored.tag (U : Stored u B s f) (l : E ⊕ Fin r) :
    u.p.tag l<Seed.cols r n := by
  have count := U.labels
  unfold Seed.cols
  cases l with
  | inl e => have := U.aligned.normal.1 e;omega
  | inr i => rw [U.aligned.normal.2];omega

theorem Stored.price (U : Stored u B s f) (side : Bool) (l : E ⊕ Fin r) :
    atPrice s (keybase r n) (u.p.tag l) side (value u side l) := by
  have got := U.aligned.exists_at u.q.hl (side,l)
  have read := Edit.encode_slot (U.keys _ _ (by rw [List.getElem?_map,got];rfl))
  have price := congrArg Edit.Cell.price read
  unfold atPrice
  rw [show keybase r n+8*u.p.tag l+4*side.toNat=keybase r n+4*Edit.recordId side (u.p.tag l) by
    unfold Edit.recordId;omega]
  cases side <;> exact price

theorem Stored.below (U : Stored u B s f) (l : E ⊕ Fin r) :
    keybase r n+8*u.p.tag l+8≤SlotsInit.stop r n := by
  have := U.tag l
  have := tape_low r n
  unfold SlotsInit.stop Seed.cols at *
  omega

def vector (u : Stage c E E) (side : Bool) := value u side ∘ Plate.rowTag u side

theorem Stored.agenda (U : Stored u B s f) (low : SlotsInit.stop r n≤p) (side : Bool) :
    Agenda s p r (SlotsInit.index side r n) (keybase r n) side (List.ofFn (vector u side)) := by
  intro j x hj
  have lt : j < r := by
    by_contra! hi
    rw [List.getElem?_eq_none (by simpa using hi)] at hj;contradiction
  rw [List.getElem?_eq_getElem (by simpa using lt),List.getElem_ofFn,Option.some.injEq] at hj
  subst x
  let i : Fin r := ⟨j,lt⟩
  let l := Plate.rowTag u side i
  have sz := (SlotsInit.bounds side r n).2
  have hr : r≤Seed.cols r n := Nat.le_add_right _ _
  refine ⟨by omega,U.clean side l,u.p.tag l,(U.below l).trans low,?_,U.price side l⟩
  rw [←U.basic side i]
  exact (U.slots side).fwd (.inl i)

def atIdx (u : Stage c E E) (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)) (side : Bool) (j : ℕ) :=
  if h : j<Seed.cols r n then value u side (π.symm ⟨j,h⟩) else 0

theorem Stored.source (U : Stored u B s f) (tag : ∀ z, (π z).val=u.p.tag z)
    (low : SlotsInit.stop r n≤p) (side : Bool) :
    Lookup.Source s r (keybase r n) p 0 (Seed.cols r n) side (atIdx u π side) := by
  intro j _ hj
  rw [Nat.zero_add] at hj
  let i : Fin (Seed.cols r n) := ⟨j,hj⟩
  let l := π.symm i
  have e : u.p.tag l=j := (tag l).symm.trans (congrArg Fin.val (π.apply_symm_apply i))
  rw [atIdx,dite_eq_left hj]
  refine ⟨?_,U.clean side l,?_⟩
  · rw [←e];exact (U.below l).trans low
  · have pt := U.price side l
    rw [e] at pt
    exact pt

def Picture (t : State b) (u : Stage c E E) (side : Bool) (d : ℕ) :=
  ∀ l, t.mem (word b (d+u.p.tag l))=word b (Stripe.token u side l)

theorem picture (U : Stored u B s f) (tag : ∀ z, (π z).val=u.p.tag z)
    (map : ∀ j<Seed.cols r n, t.mem (word b (d+j))=
      word b (Lane.serial (vector u side) (atIdx u π side (0+j)))) :
    Picture t u side d := by
  intro l
  rw [map _ (U.tag l),Nat.zero_add,atIdx,dite_eq_left (U.tag l),
    show (⟨u.p.tag l,U.tag l⟩ : Fin (Seed.cols r n))=π l from Fin.ext (tag l).symm,
    π.symm_apply_apply]
  cases side <;> rfl

end WMI.PivotCache.Rebase.Register.Preflight
