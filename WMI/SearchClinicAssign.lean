import WMI.SearchClinicLayout

/-! # No endpoint or source parameters are supplied as advice -/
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

set_option maxHeartbeats 1350000 in
theorem assign (E : Entry s a r n count maskBase mapL mapR basic fwd inv) :
    Layout (execute relocate s) a r n count maskBase mapL mapR basic fwd inv := by
  let t := execute relocate s
  have v213 : t.reg 213=word b (cols r n) := by
    change Bin.eval .add (s.reg 211) (s.reg 212)=_
    rw [E.rank,E.size,wAdd]
  have v217 : t.reg 217=word b (beginSlots a r n) := by
    change Bin.eval .add (s.reg 220) (Bin.eval .mul (word b 94) (t.reg 213))=_
    rw [E.low,v213,wMul,wAdd];rfl
  have v215 : t.reg 215=word b (bank (beginSlots a r n) r n 1) := by
    change Bin.eval .add (t.reg 217) (t.reg 213)=_
    rw [v217,v213,wAdd]
    congr 1;unfold bank;omega
  have v216 : t.reg 216=word b (bank (beginSlots a r n) r n 2) := by
    change Bin.eval .add (t.reg 215) (t.reg 213)=_
    rw [v215,v213,wAdd]
    congr 1;unfold bank;omega
  have v218 : t.reg 218=word b (bank (beginSlots a r n) r n 3) := by
    change Bin.eval .add (t.reg 216) (t.reg 213)=_
    rw [v216,v213,wAdd]
    congr 1;unfold bank;omega
  have v219 : t.reg 219=word b (bank (beginSlots a r n) r n 3+r) := by
    change Bin.eval .add (t.reg 218) (s.reg 211)=_
    rw [v218,E.rank,wAdd]
  have v230 : t.reg 230=word b (off a r n 62) := by
    change Bin.eval .add (s.reg 220) (Bin.eval .mul (word b 62) (t.reg 213))=_
    rw [E.low,v213,wMul,wAdd];rfl
  have v232 : t.reg 232=word b (off a r n 99) := by
    change Bin.eval .add (s.reg 220) (Bin.eval .mul (word b 99) (t.reg 213))=_
    rw [E.low,v213,wMul,wAdd];rfl
  have v233 : t.reg 233=word b (off a r n 101) := by
    change Bin.eval .add (s.reg 220) (Bin.eval .mul (word b 101) (t.reg 213))=_
    rw [E.low,v213,wMul,wAdd];rfl
  have v234 : t.reg 234=word b (off a r n 103) := by
    change Bin.eval .add (s.reg 220) (Bin.eval .mul (word b 103) (t.reg 213))=_
    rw [E.low,v213,wMul,wAdd];rfl
  have v235 : t.reg 235=word b (off a r n 110) := by
    change Bin.eval .add (s.reg 220) (Bin.eval .mul (word b 110) (t.reg 213))=_
    rw [E.low,v213,wMul,wAdd];rfl
  have v236 : t.reg 236=word b (rightStart a r n) := by
    change Bin.eval .add (t.reg 235) (Bin.eval .mul (s.reg 211) (s.reg 135))=_
    rw [v235,E.rank,E.width,wMul,wAdd];rfl
  have v237 : t.reg 237=word b (off a r n 26) := by
    change Bin.eval .add (s.reg 220) (Bin.eval .mul (word b 26) (t.reg 213))=_
    rw [E.low,v213,wMul,wAdd];rfl
  have v238 : t.reg 238=word b (off a r n 27) := by
    change Bin.eval .add (s.reg 220) (Bin.eval .mul (word b 27) (t.reg 213))=_
    rw [E.low,v213,wMul,wAdd];rfl
  exact ⟨⟨E.rank,E.size,v213,E.active,v215,v216,v217,v218,v219,E.left,E.cols,
    E.perm,E.inverse,E.right⟩,⟨E.low,E.total,v230,v232,v233⟩,v234,v235,v236,v237,v238,E.width⟩

end WMI.Search.Build.Band.Clinic
