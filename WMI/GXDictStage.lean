import WMI.GXDictInit
import WMI.GXEditStage
import WMI.PivotRebaseSafety

/-!
# Dictionary input from the actual paired edit and numerical cache

The permanent labels in the pivot kernel and in the edited parser
tape coincide. Neither the basic prices nor the membership or rank
of a quotient are extra inputs to this program. Bounds are obtained
from the changing deficit and the digit controller's bit envelope.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth
open WMI.GX.Net.Priority WMI.Search WMI.PivotCache.Seed
open WMI.PivotCache.Twin WMI.PivotCache.Rebase

variable {F : Type} [Field F] {r n b q g h d i p a : ℕ}
variable {s : State b} {e : F ≃ Fin q} {hb : logUnit n ≤ b}
variable {A : Problem F r n} {m : Match A d (i+1)} {u : Solver.Phase m}
variable {B : WMI.PivotCache.Twin.Book F r n}
variable {es : List Event} {f : V (Solver.Ground n r) r → Bool}

def edited (u : Solver.Phase m) (es : List Event) (side : Bool) : Labels (Solver.Ground n r) r :=
  if side then u.p.editedRight u.state es u.y else u.p.editedLeft u.state es u.x

def basis (u : Solver.Phase m) (side : Bool) : Fin r → Label r n :=
  if side then u.state.b₁ else u.state.b₀

theorem price_at (aligned : Edit.Aligned u.p u.q.labels)
    (after : Edit.After u s a es f) (side : Bool) (j : Label r n) :
    atPrice s a (u.p.tag j) side (edited u es side j) := by
  have got := aligned.exists_at u.q.hl (side,j)
  have read := Edit.encode_slot (after _ _ (by rw [List.getElem?_map,got];rfl))
  have price := congrArg Edit.Cell.price read
  unfold atPrice
  rw [show a+8*u.p.tag j+4*side.toNat=a+4*Edit.recordId side (u.p.tag j) by
    unfold Edit.recordId;omega]
  cases side <;> exact price

theorem edited_clean (bounds : WMI.PivotCache.Rebase.Range r n d b)
    (active : Active m) (stamp : Stamp u) (hr : 0 < r)
    (es : List Event) (side : Bool) (j : Label r n) :
    Clean b r (edited u es side j) := by
  have cap := bounds.price (l:=lengthBits r n d-(i+1)+1) (by have := active.1;omega)
  have pair := stamp.paid hr j
  have hx := (Stage.editedLeft_le (p:=u.p) (es:=es) (s:=u.state) u.x j).trans
    (Nat.add_le_add_right pair.1 1)
  have hy := (Stage.editedRight_le (p:=u.p) (es:=es) (s:=u.state) u.y j).trans
    (Nat.add_le_add_right pair.2 1)
  have := (Lane.radix_size r).2
  rw [←envelope_step] at cap hx hy
  unfold Clean edited
  split <;> omega

def Agrees (B : WMI.PivotCache.Twin.Book F r n) (u : Solver.Phase m) :=
  WMI.PivotCache.Twin.Aligned (WMI.PivotCache.Seed.index r n) finSumFinEquiv finSumFinEquiv B u

theorem forward (present : Present e B s hb g h) (maps : Agrees B u) (side : Bool) (j : Fin r) :
    s.mem (word b (WMI.PivotCache.SlotsInit.index side r n+j.val)) = word b (u.p.tag (basis u side j)) := by
  have img := (present.image side).fwd (.inl j)
  change s.mem (word b (WMI.PivotCache.SlotsInit.index side r n+j.val)) = word b ((B.layout side).basic j).val at img
  rw [img,maps.tags]
  cases side
  · rw [maps.left.basic,u.q.grid.left];rfl
  · rw [maps.right.basic,u.q.grid.right];rfl

theorem agenda_of_tape (bounds : WMI.PivotCache.Rebase.Range r n d b)
    (active : Active m) (stamp : Stamp u) (hr : 0 < r)
    (aligned : Edit.Aligned u.p u.q.labels) (after : Edit.After u s a es f)
    (present : Present e B s hb g h) (maps : Agrees B u) (side : Bool)
    (hs : WMI.PivotCache.SlotsInit.stop r n ≤ p) (ha : a+8*WMI.PivotCache.Seed.cols r n ≤ p) :
    Agenda s p r (WMI.PivotCache.SlotsInit.index side r n) a side (List.ofFn (edited u es side ∘ basis u side)) := by
  intro j x hj
  have lt : j < r := by
    by_contra! hi
    rw [List.getElem?_eq_none (by simpa using hi)] at hj;contradiction
  rw [List.getElem?_eq_getElem (by simpa using lt),List.getElem_ofFn,Option.some.injEq] at hj
  subst x
  let l := basis u side ⟨j,lt⟩
  refine ⟨?_,edited_clean bounds active stamp hr es side l,u.p.tag l,?_,
    forward present maps side ⟨j,lt⟩,price_at aligned after side l⟩
  · unfold WMI.PivotCache.SlotsInit.stop WMI.PivotCache.Seed.cols at hs
    unfold WMI.PivotCache.SlotsInit.index WMI.PivotCache.Seed.cols
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  · rw [maps.tags]
    have := ((WMI.PivotCache.Seed.index r n) l).isLt
    omega

theorem from_tape (bounds : WMI.PivotCache.Rebase.Range r n d b)
    (active : Active m) (stamp : Stamp u) (hr : 0 < r)
    (aligned : Edit.Aligned u.p u.q.labels) (after : Edit.After u s a es f)
    (present : Present e B s hb g h) (maps : Agrees B u) (side : Bool)
    (hs : WMI.PivotCache.SlotsInit.stop r n ≤ p) (ha : a+8*WMI.PivotCache.Seed.cols r n ≤ p)
    (args : Input s p r (WMI.PivotCache.SlotsInit.index side r n) a) (room : p+2*r < 2^b) :
    ∃ t k, ∃ zs : List ℕ, Exec (construct side) s k t ∧ k ≤ buildFee r ∧
      Visiting t p r zs.length (WMI.PivotCache.SlotsInit.index side r n+r) a 0 side ∧
      Words t p zs ∧ Exact b (edited u es side ∘ basis u side) zs ∧ Frame s t p (2*r) :=
  constructed args (edited_clean bounds active stamp hr es side (.inr ⟨0,hr⟩)).span room
    (agenda_of_tape bounds active stamp hr aligned after present maps side hs ha)

end WMI.GX.Net.Physical.Book.Link.Build
