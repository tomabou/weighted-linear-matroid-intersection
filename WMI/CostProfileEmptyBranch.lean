import WMI.CostProfileEmptyResident

/-! Branch using the real counted profile header: only positive
selection sizes reach the inverse-based residual core. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed.Walk WMI.TensorPrune.Order WMI.TensorPrune.Residual
variable {F : Type} [Field F] {b q H bits p0 : ℕ} {g : Layout}

def NonemptyCore (e : F ≃ Fin q) (g : Layout) (_C : AnyAllocation e g b bits p0 H)
    (core : Cmd) (fee : ℕ → ℕ) (work : ℕ) :=
  ∀ {i h p d src W s} {M : Matrix (Fin (height h+height h)) (Fin g.columns) F}
    {S : Finset (Fin g.columns)},
    PlacedValid g b q p0 H i (h+1) p d src W →
    Header g s → Cursor s i (h+1) (p+1) (d+1) 1 → Addresses s g q H i h src →
    Resident e s g i src M →
    0 < S.card → Plan h (top M) S → WMI.Cost.Merge.OrderedTape s (g.out (2*i)) S →
    ∃ (t : State b) (k : ℕ) (L : (Fin (height h) → F) →ₗ[F] (Fin (height h) → F)),
      Exec core s k t ∧ k≤fee h ∧ Header g t ∧
      (∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=s.reg z) ∧
      t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧ CoreFrame s t g q H i h work ∧
      (∀ j ∈ S, col (bottom M) j = L (col (top M) j)) ∧
      PackedMat e t g (imageAt g q H (2*i+1))
        (Matrix.of fun j x => lower (col (top M)) (col (bottom M)) L x j)


def emptyOrCore (pos : Cmd) : Cmd :=
  .seq (.op (.load 169 175)) (.branch 169 pos Empty.code)

def feeWithEmpty (g : Layout) (q : ℕ) (fee : ℕ → ℕ) (h : ℕ) :=
  max (fee h+3) (Empty.ticks g q h+2)

theorem empty_or_core {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H)
    (pos : Cmd) (fee : ℕ → ℕ) (work : ℕ) (room : ResidualRoom g b q H work)
    (hp : NonemptyCore e g C pos fee work) :
    ResidualCore e g C (emptyOrCore pos) (feeWithEmpty g q fee) work := by
  intro i h p d src W s M S V Hs A addr I hs T
  let t := (Op.load 169 175).exec s
  have th : Header g t := ⟨Hs.metadata,Hs.tapes,Hs.slots,Hs.packets,Hs.lanes,Hs.width,Hs.mask,Hs.half⟩
  have ta : Cursor t i (h+1) (p+1) (d+1) 1 := ⟨A.node,A.rank,A.top,A.depth,A.run,A.mode,A.one⟩
  have ad : Addresses t g q H i h src :=
    ⟨addr.target,addr.metaRight,addr.work,addr.source,addr.leftTape,addr.height,addr.rowPitch,addr.imagePitch⟩
  have regs (r : Reg) (hl : 169<r.val) : t.reg r=s.reg r := by
    change (s.put 169 (s.mem (s.reg 175))).reg r = s.reg r
    exact State.put_ne _ _ (by intro e;rw [e] at hl;omega)
  have tm : t.mem=s.mem := rfl
  let tx := OrderedTape.keep_mem (v:=t) T tm
  have hI : Resident e t g i src M := ⟨I.pointer,I.matrix⟩
  have hcount : t.reg 169 = word b S.card := by
    change s.mem (s.reg 175) = _
    rw [addr.leftTape,T.counted.1,T.length_eq]
  by_cases size : 0 < S.card
  · have cap := (Plan.size_le hs).trans ((show height h≤height (h+1) by simp [height]).trans (C.scope V.base).size)
    have Hf := C.base.arena.ptrFit
    have ht : t.reg 169≠word b 0 := hcount ▸ wNonzero (by omega) size
    obtain ⟨u,k,L,he,hk,uh,uf,u₁,u₂,uFrame,ag,mat⟩ := hp V th ta ad hI size hs tx
    refine ⟨u,_,L,.seq .op (.yes ht he),?_,uh,?_,u₁,u₂,uFrame,ag,mat⟩
    · unfold feeWithEmpty
      exact (show 1+(1+k+1)≤fee h+3 by omega).trans (le_max_left _ _)
    · intro z h₁ h₂
      exact (uf z h₁ h₂).trans (regs z (by omega))
  · have hzS : S=∅ := Finset.card_eq_zero.mp (by omega)
    have ht : t.reg 169=word b 0 := by rw [hcount,hzS,Finset.card_empty]
    obtain ⟨u,hu,uH,uK,fr,mat⟩ := Empty.bottom e C V room th ad M hI.matrix
    have H1 : ∀ j∈S, col (bottom M) j =
        (0 : (Fin (height h) → F) →ₗ[F] (Fin (height h) → F)) (col (top M) j) := by
      simp [hzS]
    have Heq : (Matrix.of fun j e => lower (col (top M)) (col (bottom M))
        (0 : (Fin (height h) → F) →ₗ[F] (Fin (height h) → F)) e j) = bottom M := by
      ext i j
      simp [lower,col]
    refine ⟨u,_,0,.seq .op (.no ht hu),?_,uH,?_ ,uK 171 (.inr (by decide)),
      uK 172 (.inr (by decide)),fr,H1,?_⟩
    · unfold feeWithEmpty
      exact (show 1+(1+Empty.ticks g q h)≤Empty.ticks g q h+2 by omega).trans (le_max_right _ _)
    · intro z h₁ h₂
      exact (uK z (.inr (by omega))).trans (regs z (by omega))
    · rw [Heq];exact mat

end WMI.Cost.ProfileDriver

