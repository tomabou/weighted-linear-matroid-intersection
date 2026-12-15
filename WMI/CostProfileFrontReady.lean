import WMI.CostProfileFront
import WMI.CostProfileGroupDriver

/-! Start the native grouped Schur kernel from the actual charged front
program, not from a supplied Ready state or an advice minor. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge
open WMI.TensorPrune WMI.TensorPrune.Order WMI.TensorPrune.GatherSetup
variable {F : Type} [Field F] [DecidableEq F] {b q H h i p d src bits p0 work : ℕ}
variable {g : Layout} {s t : State b}

theorem Cursor.eq_regs {i h p d mode : ℕ} (A : Cursor s i h p d mode) (B : Cursor t i h p d mode)
    (z : Reg) (h₁ : 220≤z.val) (h₂ : z.val≤226) : t.reg z=s.reg z := by
  have E : z.val=220 ∨ z.val=221 ∨ z.val=222 ∨ z.val=223 ∨ z.val=224 ∨ z.val=225 ∨ z.val=226 := by omega
  rcases E with e|e|e|e|e|e|e
  · rw [show z=(220 : Reg) from Fin.ext e,B.node,A.node]
  · rw [show z=(221 : Reg) from Fin.ext e,B.rank,A.rank]
  · rw [show z=(222 : Reg) from Fin.ext e,B.top,A.top]
  · rw [show z=(223 : Reg) from Fin.ext e,B.depth,A.depth]
  · rw [show z=(224 : Reg) from Fin.ext e,B.run,A.run]
  · rw [show z=(225 : Reg) from Fin.ext e,B.mode,A.mode]
  · rw [show z=(226 : Reg) from Fin.ext e,B.one,A.one]

theorem front_ready (e : F ≃ Fin q) {W : Word b → Prop}
    (C : AnyAllocation e g b bits p0 H) (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (hdr : Header g s) (cur : Cursor s i (h+1) (p+1) (d+1) 1) (a : Addresses s g q H i h src)
    (slots : g.slots=2^H+1) {M : Matrix (Fin (height (h+1))) (Fin g.columns) F}
    (input : Resident e s g i src M) {S : Finset (Fin g.columns)} (Pl : Plan h (top M) S)
    (T : OrderedTape s (g.out (2*i)) S)
    (R : ResidualRoom g b q H work)
    (fit : Groups.ABI.suffix q (workAt g q H) (height h) T.indices.length≤workAt g q H+work) :
    ∃ (t : State b) (n : ℕ) (sel : Fin T.indices.length → Fin (height h))
      (I : Gauss.Square F T.indices.length),
      Exec (frontCode e) s n t ∧ n≤frontTicks q (2^h) T.indices.length b ∧
      Schur.LeftInverse (top M) sel (GatherBridge.selection T) I ∧
      Groups.Ready e g H i h src M sel (Schur.factor (bottom M) (GatherBridge.selection T) I) s t ∧
      CoreFrame s t g q H i h work := by
  let w := workAt g q H
  let k := T.indices.length
  have fit' : Groups.ABI.suffix q w (2^h) k≤w+work := by rw [←height_eq];exact fit
  obtain ⟨t,n,sel,I,he,hn,hi,hTape,hFac,hHdr,hCur,hAddr,hn163,hF⟩ :=
    front_exec e C V hdr cur a slots input Pl T (fit'.trans_lt R.fit)
  have bound : w≤Groups.ABI.suffix q w (2^h) k := Groups.ABI.prefix_start
  have hmax : w+(Groups.ABI.suffix q w (2^h) k-w)≤w+work := by omega
  have F : CoreFrame s t g q H i h work := CoreFrame.of_work hF (Nat.le_refl _) hmax
  have hTape' : Augment.Tape t (outputAt w (height h) k) sel := by
    intro j
    rw [show outputAt w (height h) k=outputAt w (2^h) k from congrArg (fun z => outputAt w z k) (height_eq h)]
    exact hTape j
  have fac : Broadcast.Raw e t (SchurCoeffBridge.targetAt q w (height h) k)
      (Schur.factor (bottom M) (GatherBridge.selection T) I) := by
    intro i j
    let a : Fin (2^h) := i.cast (height_eq h)
    change t.mem (word b (SchurCoeffBridge.targetAt q w (height h) k+(i.val*k+j.val))) =
      word b (e ((Schur.factor (bottom M) (GatherBridge.selection T) I) i j)).val
    rw [show SchurCoeffBridge.targetAt q w (height h) k=SchurCoeffBridge.targetAt q w (2^h) k from
      congrArg (fun z => SchurCoeffBridge.targetAt q w z k) (height_eq h)]
    exact hFac a j
  exact ⟨t,n,sel,I,he,hn,hi,⟨hHdr,hAddr,F.parent C V input,hn163,cur.eq_regs hCur,hTape',fac⟩,F⟩

end WMI.Cost.ProfileDriver
