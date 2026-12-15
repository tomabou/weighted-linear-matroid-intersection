import WMI.SearchSeekPair
import WMI.SearchBandSource
import WMI.PivotIndexIota

/-!
# Static interior addresses for a single mobile trial

The split directory, sorted rank, token and mode bands are followed
by both permuted views, both clipped endpoint streams, a single
identity list, and two broadcast source banks.
-/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather

open Machine WMI.Packed.Walk
variable {count top addr maskBase mapL mapR basic fwd inv : ℕ}
variable {keys : ℕ → ℕ}

def off (a r n i : ℕ) := a+i*cols r n
def beginSlots (a r n : ℕ) := off a r n 94
def rightStart (a r n : ℕ) := off a r n 110+r*planes r
def head (a r n : ℕ) := a+110*cols r n+(cols r n+r)*planes r

theorem head_eq (a r n : ℕ) : head a r n=rightStart a r n+cols r n*planes r := by
  unfold head rightStart off
  rw [add_mul];omega

structure Layout (s : State b) (a r n count active mapL mapR basic fwd inv : ℕ) : Prop where
  ports : Ports s (beginSlots a r n) r n active mapL mapR basic fwd inv
  seek : Seek.Params s a count (off a r n 62) (off a r n 99) (off a r n 101)
  uniform : s.reg 234=word b (off a r n 103)
  rowsL : s.reg 235=word b (off a r n 110)
  rowsR : s.reg 236=word b (rightStart a r n)
  namesL : s.reg 237=word b (off a r n 26)
  namesR : s.reg 238=word b (off a r n 27)
  width : s.reg 135=word b (planes r)

def carried (i : Reg) := 33 < i.val ∧ Machine.keep i

theorem Layout.keep
    (L : Layout s a r n count maskBase mapL mapR basic fwd inv)
    (fr : ∀ i, carried i → t.reg i=s.reg i) :
    Layout t a r n count maskBase mapL mapR basic fwd inv := by
  obtain ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₀,b₁,b₂,b₃,b₄⟩,
    ⟨b₅,b₆,b₇,b₈,b₉⟩,b₀,c₁,c₂,c₃,c₄,c₅⟩ := L
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals rwa [fr _ (by unfold carried Machine.keep;decide)]

structure Entry (s : State b) (a r n count active mapL mapR basic fwd inv : ℕ) : Prop where
  rank : s.reg 211=word b r
  size : s.reg 212=word b (n+r)
  active : s.reg 214=word b active
  left : s.reg 226=word b mapL
  cols : s.reg 227=word b basic
  perm : s.reg 228=word b fwd
  inverse : s.reg 178=word b inv
  right : s.reg 179=word b mapR
  low : s.reg 220=word b a
  total : s.reg 52=word b count
  width : s.reg 135=word b (planes r)

def relocate : List Op :=
  [.alu .add 213 211 212,.mov 229 178,.mov 231 52,
   .lit 217 94,.alu .mul 217 217 213,.alu .add 217 220 217,
   .alu .add 215 217 213,.alu .add 216 215 213,.alu .add 218 216 213,.alu .add 219 218 211,
   .lit 230 62,.alu .mul 230 230 213,.alu .add 230 220 230,
   .lit 232 99,.alu .mul 232 232 213,.alu .add 232 220 232,
   .lit 233 101,.alu .mul 233 233 213,.alu .add 233 220 233,
   .lit 234 103,.alu .mul 234 234 213,.alu .add 234 220 234,
   .lit 235 110,.alu .mul 235 235 213,.alu .add 235 220 235,
   .alu .mul 236 211 135,.alu .add 236 235 236,
   .lit 237 26,.alu .mul 237 237 213,.alu .add 237 220 237,
   .lit 238 27,.alu .mul 238 238 213,.alu .add 238 220 238]

theorem relocate_keep (i : Reg)
    (keep : i.val<211 ∨ i=220 ∨ i=222 ∨ i=223 ∨ 239 ≤ i.val) :
    (execute relocate s).reg i=s.reg i := by
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  have ne (j : Reg) (le : 211≤j.val ∧ j.val<239 ∧ j≠220 ∧ j≠222 ∧ j≠223) :
      i≠j := by
    rintro rfl
    rcases keep with h|h|h|h|h
    · omega
    · exact le.2.2.1 h
    · exact le.2.2.2.1 h
    · exact le.2.2.2.2 h
    · omega
  simp only [relocate,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Build.Band.Clinic
