import WMI.SearchClinicFoot
import WMI.SearchNavSweep

/-! # Carried state for an in-order traversal of all real split columns -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}

variable {γ γ' io : ℕ} {η time : ℝ} {P : Twin.Engines enc η γ γ'}
variable {Bk : Twin.Book K r n} {perm : Bool → Equiv.Perm (Fin (cols r n))}
variable {hb : 2^H≤b}

open WMI.Search.Build.Rebase.DynamicLayout WMI.PivotCache.TwinDual
variable {E : Type} {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c E E}
variable [DecidableEq E] [DecidableEq K]
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)}
variable {ρ : Equiv.Perm (Fin r)} {X : BandTwin.Shape A n}
variable {G : Grid b} {lo hi : ℕ} {δ : ℝ} {keys : ℕ → ℕ}
noncomputable section


def carriedPanel (i : Reg) := 36 ≤ i.val ∧ i.val≤39 ∨ i=90 ∨ i=91 ∨ 135 ≤ i.val

def protectedPanel (i : Reg) := 31 ≤ i.val ∧ i.val≤49 ∨ i=90 ∨ i=91 ∨ 135 ≤ i.val

def fixedPanel (i : Reg) := 31 ≤ i.val ∧ i.val≤49 ∨ 90 ≤ i.val ∧ i.val≤92 ∨ 135 ≤ i.val

theorem byNav : Nav.Sweep.Stable carriedPanel := by
  constructor
  · intro i hi;unfold carriedPanel at hi;unfold Nav.Protected
    rcases hi with h|rfl|rfl|h <;> first | decide | omega
  · intro i hi
    have : 36 ≤ i.val := by
      rcases hi with h|rfl|rfl|h <;> first | decide | omega
    have ne (j : Reg) (lt : j.val<36) : i≠j := by rintro rfl;omega
    exact ⟨ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩

theorem byPanel (i : Reg) (hi : Nav.Sweep.pins carriedPanel i) : protectedPanel i := by
  unfold protectedPanel
  rcases hi with h|rfl|rfl|rfl|rfl|rfl|rfl <;> try decide
  rcases h with h|rfl|rfl|h <;> first | decide | omega

theorem byFixed (i : Reg) (hi : protectedPanel i) : fixedPanel i := by
  unfold fixedPanel
  rcases hi with h|rfl|rfl|h <;> first | decide | omega

theorem byEmit (i : Reg) (hi : fixedPanel i) : survives i := by
  unfold survives;unfold fixedPanel at hi;omega

structure Roster (P : Twin.Engines enc η γ γ') (Bk : Twin.Book K r n)
    (perm : Bool → Equiv.Perm (Fin (cols r n))) (s : State b) (a H g : ℕ) : Prop where
  mapped : plan s (VBank.Z P r n H perm) a (Cuts.total r) (P.cell n+5)
    (ReverseMirror.Place.map P n)
  data : Fields P Bk s H perm
  bits : s.reg 136=word b b
  lanes : s.reg 137=word b (2^H)
  depth : s.reg 138=word b H
  slab : s.reg 139=word b (PanelLease.slab (cols r n+b) g)
  span : s.reg 140=word b (PanelLease.extent (cols r n+b) g)
  dyad : s.reg 145=word b (2^((b-1).log2))
  base : s.reg 222=word b (a+headerDelta r (cols r n))
  stride : s.reg 223=word b (headerStride r (cols r n) b)

omit [DecidableEq K] in
theorem Roster.keep (Y : Roster P Bk perm s a H g)
    (fr : ∀ i : Reg, 135 ≤ i.val → t.reg i=s.reg i) :
    Roster P Bk perm t a H g := by
  obtain ⟨⟨⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₀,b₁,b₂,b₃,b₄⟩,
    ⟨b₅,b₆,b₇,b₈,b₉⟩,b₀,c₁,c₂,c₃,c₄,c₅⟩,
    ⟨_,_,_,_,_,_,d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,d₉,d₀,e₁,e₂⟩,
    h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := Y
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rwa [fr _ (by decide)]

def appoint : List Op := [.alu .mul 92 35 223,.alu .add 92 222 92]

def measure (side : Bool) : List Op :=
  [.alu .add 50 (if side then 233 else 232) 35,.load 50 50,
   .alu .add 51 (if side then 233 else 232) 40,.load 51 51,.alu .sub 51 51 50]

def wing (q zeroIdx : ℕ) (side : Bool) :=
  Cmd.seq (block (measure side)) (imprint q zeroIdx side)

def inner (q zeroIdx : ℕ) :=
  Cmd.seq (block appoint) (.seq (wing q zeroIdx false) (.seq (wing q zeroIdx true) header))

def middle (q zeroIdx : ℕ) := Cmd.seq phase (Nav.Sweep.code (inner q zeroIdx))

omit [DecidableEq K] in
theorem appoint_exec (R : Roster P Bk perm s a H g)
    (index : s.reg 35=word b i) :
    let t := execute appoint s
    t.reg 92=word b (a+headerDelta r (cols r n)+i*headerStride r (cols r n) b) ∧
      ∀ j : Reg, protectedPanel j → t.reg j=s.reg j := by
  refine ⟨?_,?_⟩
  · change Bin.eval .add (s.reg 222) (Bin.eval .mul (s.reg 35) (s.reg 223))=_
    rw [index,R.stride,R.base,wMul,wAdd]
  · intro j hj
    have ne : j≠92 := by rintro rfl;exact (by unfold protectedPanel;decide : ¬protectedPanel 92) hj
    apply PivotCache.Move.Preserves.value (block_exec _ _)
    simp [block,appoint, PivotCache.Move.Preserves,ne]

theorem measure_keep (i : Reg) (hi : fixedPanel i) :
    (execute (measure side) s).reg i=s.reg i := by
  have ne (j : Reg) (hj : ¬fixedPanel j) : i≠j := by rintro rfl;exact hj hi
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp [block,measure,PivotCache.Move.Preserves,
    ne 50 (by unfold fixedPanel;decide), ne 51 (by unfold fixedPanel;decide)]

end
end WMI.Search.Build.Band.Clinic
