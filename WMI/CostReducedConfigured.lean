import WMI.CostReducedFamily
import WMI.CostRankPolyFrame

/-! Choosing compact constants independently of input dimensions.
Only the actual measured archive/search producer remains a supplier for
the compact wrapper. The published width is the final code's width. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.Cost.Wide
open WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
noncomputable section
variable {F : Type} [Field F] {Q : ℕ} {η : ℝ}
local instance decEqConfigured : DecidableEq F := Classical.decEq F
variable {e : F ≃ Fin Q} {g h : ℕ}

def compactCode (B : Twin.Engines e η g h) (y j : ℕ) (setup left right : Cmd) : Cmd :=
  scaleCode B (compactEcho B (B.tier y) j setup left right (Register.Generic.Echo.orient B))

def compactSpan (B : Twin.Engines e η g h) (y j : ℕ) (setup left right : Cmd) : ℕ :=
  (ScaleLoop.program (echoLap B (B.tier y) j setup left right) (flushCompact B)).span+
  (Register.Generic.Echo.period B (Register.Generic.highProbe setup left right)).span+
  (WMI.PivotCache.TwinDual.Cold.code Q g h 8).span+
  (ReverseMirror.Place.boot B).span+
  (WMI.PivotCache.TwinDual.Cold.Enter.code B).span

def compactBranch (B : Twin.Engines e η g h) : ℕ :=
  8+ B.reserve+3+B.tier (Q+25)+(SortedStep.slot B+3)

def compactSpare (B : Twin.Engines e η g h) (y j cw cv : ℕ) (setup left right : Cmd) : ℕ :=
  compactSpan B y j setup left right+Q+cw+cv+B.cw false+B.cw true+1

def compactWidth (text : Program) (d qB spare : ℕ) : ℕ :=
  factor text Q d (Unified.workExp d qB spare)

def compactClock (B : Twin.Engines e η g h) (_y _j M C : ℕ) : ℕ :=
  102*M*2^4*(C+1)^3+overheadRate B

def CompactSupplied (B : Twin.Engines e η g h) {r n : ℕ} (a : Problem F r n)
    (d b y j : ℕ) (setup left right : Cmd) (N : ℝ) : Prop :=
  ∀ (hb : 1<b) {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {i : ℕ}
      {m : Current a keep d (i+1)} {u s book perm f},
    keep.card≤r^2 → Budget m → u.q.cut=0 → Leaf B m lab hb (B.tier y) j u s book perm f →
    Register.Generic.Echo.Guard B 0 (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) u perm book s →
    Register.Generic.HighWork B (VBank.Z B r keep.card 0 perm) u s setup left right (B.tier y)
      (N*selectTower r keep.card b 4 3)

def CompactDeploy (B : Twin.Engines e η g h) (d qB cw y j : ℕ) (setup left right : Cmd) (N : ℝ) : Prop :=
  ∀ {r n : ℕ} (a : Problem F r n), a.admissible d → 2≤r → WideFull.Mode n r qB →
    CompactSupplied B a d (wordBits cw n) y j setup left right N

theorem compact_configured (B : Twin.Engines e η g h) (d y j : ℕ) (setup left right : Cmd)
    (hg : 9≤g) (hy : 3≤y) (hη : 0≤η) (hhalf : η≤1) :
    ∃ spare₀, ∀ (qB spare : ℕ) (text : Program) (N : ℝ) (M : ℕ),
      compactBranch B≤qB → spare₀≤spare → 0≤N →
      selectC B (B.tier y) j N≤M →
      let C := compactWidth (Q:=Q) text d qB spare
      CompactDeploy B d qB C y j setup left right N →
      ∀ {r n : ℕ} (a : Problem F r n) (ha : a.admissible d), 2≤r → WideFull.Mode n r qB →
        Nonempty (WideOuter.Enough.Kernel e ha (wordBits C n) (compactCode B y j setup left right) η
          (UnifiedPoly.compactTariff (compactClock B y j M C) 8 4 n r)) := by
  obtain ⟨cw,cv,conf⟩ := compact_family (η:=η) e g h
  refine ⟨compactSpare B y j cw cv setup left right,?_⟩
  intro qB spare text N M branch sp N₀ pay C cfg r n a ha rank wide
  let w := Unified.workExp d qB spare
  let b := wordBits C n
  have w0 : d+6+spare≤w := le_max_left _ _
  have wS : spare≤w := (Nat.le_add_left _ _).trans w0
  have cw0 : w≤C := by unfold C compactWidth factor w;omega
  have spC := sp.trans (wS.trans cw0)
  have ln : 0<logUnit n := Nat.succ_pos _
  have hb : 1<b := by
    have ht : 1<spare+6 := by omega
    have CW := Nat.le_mul_of_pos_right C ln
    exact (ht.trans_le (show spare+6≤C by omega)).trans_le CW
  have c0 : C≤b := Nat.le_mul_of_pos_right _ ln
  have c : cw≤C := by unfold compactSpare at spC;omega
  have v : cv≤C := by unfold compactSpare at spC;omega
  have f : ∀ x, B.cw x≤C := by intro x;cases x <;> unfold compactSpare at spC <;> omega
  have qfit : Q≤b := by unfold compactSpare at spC;omega
  have hs₀ : 1≤spare := by unfold compactSpare at sp;omega
  have range : Rebase.Range r n d b := Rebase.Range.original text e ha (by omega : d+7≤w)
  have T : compactSpan B y j setup left right<2^b := by
    unfold compactSpare at spC
    exact (show compactSpan B y j setup left right≤b by omega).trans_lt Nat.lt_two_pow_self
  have textC : (WMI.PivotCache.TwinDual.Cold.Enter.code B).span<2^b := by unfold compactSpan at T;omega
  have textS : (ScaleLoop.program (echoLap B (B.tier y) j setup left right) (flushCompact B)).span<2^b := by
    unfold compactSpan at T;omega
  have textP : (Register.Generic.Echo.period B (Register.Generic.highProbe setup left right)).span<2^b := by unfold compactSpan at T;omega
  have textR : (WMI.PivotCache.TwinDual.Cold.code Q g h 8).span<2^b := by unfold compactSpan at T;omega
  have textM : (ReverseMirror.Place.boot B).span<2^b := by unfold compactSpan at T;omega
  have pW (k : ℕ) : 0≤N*selectTower r k b 4 3 := by unfold selectTower;positivity
  have Q₀ : B.reserve+3≤qB+4 := by unfold compactBranch at branch;omega
  have Q₁ : B.tier (Q+25)≤qB+4 := by unfold compactBranch at branch;omega
  have Q₂ : SortedStep.slot B+3≤qB+4 := by unfold compactBranch at branch;omega
  have Q₃ : 2*4≤qB := by unfold compactBranch at branch;omega
  specialize conf (y:=y) (j:=j) (ρW:=4) (p:=3) (MC:=compactClock B y j M C)
    B ha hη hhalf rank wide hb qfit (show b=wordBits C n from rfl) c v f hg hy Q₀ Q₁ Q₂ range
    (by decide) (by decide) Q₃ (fun k=>N*selectTower r k b 4 3) N N₀ (fun k _ _=>pW k)
    (fun _ _ _=>le_rfl) M pay setup left right textC textS textP textR textM (cfg a ha rank wide hb) le_rfl
  exact conf

end
end WMI.Cost.WideOuter.Reduced.Lifecycle


