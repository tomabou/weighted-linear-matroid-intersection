import WMI.GXInkJoin
import WMI.GXAtlasStage

/-!
# Identifying the actual moving price planes

The binary price scatter and the packed relaxation read the same
planes and the same bit locations. A gap below the arena contains
the left-free and right-basic eligibility words. They have the same
packet stride as the price planes.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Ink
open WMI.RAM Lane Lane.Stream

variable {E K : Type} {r b p j x : ℕ} {g : Book E K r b}
variable {a : Bank} {s : State b} {eligible : Bool}

def priceBase (g : Book E K r b) (a : Bank) := (g.space.plan a).atP 0 (moving a)

theorem packetLoc (g : Book E K r b) (a : Bank) (k : ℕ) :
    (g.space.plan a).atP k (moving a) = priceBase g a + k * planes r := by
  have st : stride a.1 (moving a) (planes r) = planes r := by
    rcases a with ⟨i,j⟩;cases i <;> simp [moving,stride]
  change ptr a.1 _ _ _ _ _ = ptr a.1 _ _ _ 0 _ + _
  rw [ptr,ptr,st,Nat.zero_mul,Nat.add_zero]

theorem price_room (g : Book E K r b) (a : Bank) (width : planes r ≤ b)
    (mask : p+size b (extent g.labels.length r a) (planes r) < g.space.base) :
    Room b p (priceBase g a) (extent g.labels.length r a) (planes r) := by
  have cap := (g.space.plan a).space _ (le_refl _) (moving a)
    (by unfold moving;split <;> decide)
  rw [packetLoc] at cap
  have below : g.space.base ≤ priceBase g a :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  refine ⟨by unfold planes at width;omega,width,by unfold planes;omega,mask.trans_le below,?_⟩
  exact lt_of_le_of_lt (Nat.le_add_right _ _) cap

structure Charged (g : Book E K r b) (a : Bank) (s : State b) (p j x : ℕ)
    (eligible : Bool) : Prop where
  price : At (g.space.plan a) s g.space.positive j (moving a) x
  bit : Bits.bit (s.mem (word b (p+j/b*planes r))) (lane g.space.positive j) = eligible

theorem located {h : Room b p (priceBase g a) (extent g.labels.length r a) (planes r)}
    (hit : h.Live s j x eligible) : Charged g a s p j x eligible := by
  refine ⟨?_,hit.2⟩
  rw [At,packetLoc]
  exact hit.1

def tagAt (g : Book E K r b) (P : Priority E r) (a : Bank) (j : ℕ) :=
  ((Atlas.tags g P a)[j]?).getD 0
def valueAt (g : Book E K r b) (X : Labels E r) (a : Bank) (j : ℕ) :=
  (((g.group a)[j]?).map (fun v => X v.2)).getD 0

theorem names (g : Book E K r b) (P : Priority E r) (X : Labels E r) (a : Bank)
    {j : ℕ} (hj : j < extent g.labels.length r a) :
    ∃ v, (g.group a)[j]? = some v ∧ (Atlas.tags g P a)[j]? = some (tagAt g P a j) ∧
      tagAt g P a j = P.tag v.2 ∧ valueAt g X a j = X v.2 := by
  have lt : j < (g.group a).length := by rwa [g.group_size]
  exact ⟨_,List.getElem?_eq_getElem lt,
    by simp [Atlas.tags,tagAt,List.getElem?_eq_getElem lt],
    by simp [Atlas.tags,tagAt,List.getElem?_eq_getElem lt],
    by simp [valueAt,List.getElem?_eq_getElem lt]⟩

end WMI.GX.Net.Physical.Book.Link.Build.Ink
