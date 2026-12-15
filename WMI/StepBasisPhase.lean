import WMI.StepBasisFixed
import WMI.PivotReverseMirrorStep

/-! Actual GX staged prices and permanent tag layout produce the
immutable right-basis priority maps. Both initial and repriced key tapes
use the same physical opcode sequence. -/
namespace WMI.StepTranspose.BasisInstall.Boot
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cost
open WMI.PivotCache WMI.PivotCache.TwinDual WMI.PivotCache.Seed WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Engines Book Aligned)
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
variable {F E L R : Type} [Field F] [DecidableEq E] {b q r n H g h d i : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {s : State b}
  {B : Book F r n} {π : Bool→Fin (cols r n) ≃ Fin (cols r n)} {hb : 2^H≤b}
  {D₀ D₁ : Matrix (Fin r) E F} {c : Scale D₀ D₁} {z : Stage c L R}
  {f : V E r → Bool} {τ : (E ⊕ Fin r) ≃ Fin (cols r n)}
  {σ₀ : L ≃ Fin (n+r)} {σ₁ : R ≃ Fin (n+r)}

def tierOf (z : Stage c L R) (j : Fin r) := z.p.t true (z.p.tag (z.state.b₁ j))
def tagOf (z : Stage c L R) (j : Fin r) := z.p.tag (z.state.b₁ j)

def Priority (z : Stage c L R) (ρ : Fin r ≃ Fin r) : Prop :=
  ∀ j k : Fin r, j<k → tierOf z (ρ k)<tierOf z (ρ j) ∨
    tierOf z (ρ j)=tierOf z (ρ k) ∧ tagOf z (ρ j)<tagOf z (ρ k)

omit [DecidableEq E] in
theorem phase_exec
    (P₀ : Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb)
    (O : Twin.Aligned τ σ₀ σ₁ B z)
    (ordinal : Edit.Aligned z.p z.q.labels)
    (K : Edit.Initial z s (keybase r n) f) (height : z.q.top≤2*cols r n)
    (hL : 2^H≤n+2) (hi : Bank.ptr (Recode.Place.exponent P+3) n<2^b)
    (HD : s.reg 246=word b H) (HL : s.reg 247=word b (2^H)) :
    ∃ (t : State b) (ticks : ℕ) (ρ : Fin r ≃ Fin r),
      Exec (fixed P) s ticks t ∧ ticks≤fixedFee P H r n ∧
      ReverseMirror.Place.Maps P t r n H ρ ∧ Priority z ρ ∧ t.reg 246=word b H ∧ t.reg 247=word b (2^H) ∧
      (∀ a : Word b, Below P n a→t.mem a=s.mem a) := by
  have tags (j : Fin r) : z.p.tag (z.state.b₁ j) = ((B.layout true).labels (.inl j)).val := by
    rw [O.tags,←z.q.grid.right,←O.right.basic]
    rfl
  have tagsB (j : Fin r) : tagOf z j<Seed.cols r n := by
    rw [tagOf,tags]
    exact ((B.layout true).labels (.inl j)).isLt
  have tiers (j : Fin r) : tierOf z j≤2*Seed.cols r n := (z.bound true (z.state.b₁ j)).trans height
  have data := from_initial ordinal K (B.layout true).labels (P₀.one true).labels true z.state.b₁ tags
  have inject := tags_injective (pr:=z.p) (B.layout true).labels z.state.b₁ tags
  obtain ⟨t,ticks,ρ,go,pay,placed,asc,md,ml,frame⟩ :=
    fixed_exec P₀.rows P₀.cols HD HL (geometry P₀.room hL hi tagsB tiers) data inject
  exact ⟨t,ticks,ρ,go,pay,⟨placed.1,placed.2.1,placed.2.2⟩,asc,md,ml,frame⟩

variable {a : Problem F r n} {w : WMI.Cost.Trace.Match a d (i+1)} {U : Solver.Phase w} {flag : V (Solver.Ground n r) r → Bool}

theorem official_exec
    (P₀ : Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb)
    (admissible : a.admissible d) (O : Official B U) (mark : Stamp U)
    (K : Edit.Initial U s (keybase r n) flag) (height : U.q.top≤2*cols r n)
    (hL : 2^H≤n+2) (hi : Bank.ptr (Recode.Place.exponent P+3) n<2^b)
    (HD : s.reg 246=word b H) (HL : s.reg 247=word b (2^H)) :
    ∃ (t : State b) (ticks : ℕ) (ρ : Fin r ≃ Fin r),
      Exec (fixed P) s ticks t ∧ ticks≤fixedFee P H r n ∧
      ReverseMirror.Place.Maps P t r n H ρ ∧ Priority U ρ ∧ t.reg 246=word b H ∧ t.reg 247=word b (2^H) ∧
      (∀ a : Word b, Below P n a→t.mem a=s.mem a) :=
  phase_exec P₀ O (official admissible O mark) K height hL hi HD HL

end WMI.StepTranspose.BasisInstall.Boot
