import WMI.CostProfileGroupAux

/-! The grouped loop invariant uses only genuinely live locations:
phase and residual pins, immutable parent image, selected minor tape and
the finished scalar factor. No product warm state is assumed. -/
namespace WMI.Cost.ProfileDriver.Groups

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune WMI.TensorPrune.Order
open WMI.TensorPrune.GatherSetup
variable {F : Type} [Field F] {b q H i h src k bits p0 p d work : ℕ}
variable {s t orig : State b} {g : Layout} {W : Word b → Prop}

def contextPins (s t : State b) :=
  ∀ z : Reg, z=163 ∨ (171≤z.val ∧ z.val≤179) ∨ (220≤z.val ∧ z.val≤238) →
    t.reg z=s.reg z

structure Ready (e : F ≃ Fin q) (g : Layout) (H i h src : ℕ)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (rows : Fin k → Fin (height h)) (X : Matrix (Fin (height h)) (Fin k) F)
    (orig s : State b) : Prop where
  header : Header g s
  addresses : Addresses s g q H i h src
  resident : Resident e s g i src M
  selected : s.reg 163=word b k
  phase : ∀ z : Reg, 220≤z.val → z.val≤226 → s.reg z=orig.reg z
  tape : Augment.Tape s (outputAt (workAt g q H) (height h) k) rows
  factor : Broadcast.Raw e s (SchurCoeffBridge.targetAt q (workAt g q H) (height h) k) X

theorem contextPins.of_protected (P : Protected s t) : contextPins s t := by
  intro z hz
  rcases hz with rfl|H|H
  · exact P 163 (by decide) (by decide) (by decide)
  · exact P z (by omega) (by omega) (by omega)
  · exact P z (by omega) (by omega) (by omega)

theorem contextPins.header (P : contextPins s t) (H : Header g s) : Header g t :=
  ⟨(P 230 (by decide)).trans H.metadata,(P 231 (by decide)).trans H.tapes,
    (P 232 (by decide)).trans H.slots,(P 233 (by decide)).trans H.packets,
    (P 234 (by decide)).trans H.lanes,(P 235 (by decide)).trans H.width,
    (P 236 (by decide)).trans H.mask,(P 237 (by decide)).trans H.half⟩

theorem contextPins.addresses (P : contextPins s t) (A : Addresses s g q H i h src) :
    Addresses t g q H i h src :=
  ⟨(P 171 (by decide)).trans A.target,(P 172 (by decide)).trans A.metaRight,
    (P 173 (by decide)).trans A.work,(P 174 (by decide)).trans A.source,
    (P 175 (by decide)).trans A.leftTape,(P 176 (by decide)).trans A.height,
    (P 177 (by decide)).trans A.rowPitch,(P 179 (by decide)).trans A.imagePitch⟩

variable {e : F ≃ Fin q} {M : Matrix (Fin (height (h+1))) (Fin g.columns) F}
variable {rows : Fin k → Fin (height h)} {X : Matrix (Fin (height h)) (Fin k) F}

omit [Field F] in
theorem Ready.same_mem (A : Ready e g H i h src M rows X orig s)
    (P : contextPins s t) (Q : t.mem=s.mem) : Ready e g H i h src M rows X orig t := by
  refine ⟨P.header A.header,P.addresses A.addresses,?_,(P 163 (by decide)).trans A.selected,
    fun z lo hi => (P z (Or.inr (.inr ⟨lo,by omega⟩))).trans (A.phase z lo hi),?_,?_⟩
  · refine ⟨?_,?_⟩
    · rw [Q];exact A.resident.pointer
    · intro row j hj lane hl hw sym
      unfold hit
      rw [Q]
      exact A.resident.matrix row j hj lane hl hw sym
  · intro j
    rw [Q];exact A.tape j
  · intro i j
    rw [Q];exact A.factor i j

theorem contextPins.chosen (C : chosen s t) : contextPins s t := by
  intro z h
  have hz : z.val<180 ∨ 219<z.val := by
    rcases h with rfl|H|H
    · decide
    · omega
    · omega
  apply C.1 z (by omega)
  intro E;rw [E] at hz;omega

theorem contextPins.bump : contextPins s (execute bump s) := by
  intro z hz
  have H : z.val<180 ∨ 219<z.val := by
    rcases hz with rfl|A|A
    · decide
    · omega
    · omega
  have N (a : Reg) (ha : 180≤a.val∧a.val≤189) : z≠a := by intro E;rw [E] at H;omega
  change ((Op.alu .sub 183 183 181).exec ((Op.alu .add 180 180 181).exec s)).reg z=s.reg z
  simp [Op.exec,State.put,N 180 (by decide),N 183 (by decide)]

omit [Field F] in
theorem Ready.inv : Invariant (Ready e g H i h src M rows X orig) :=
  ⟨fun C A => A.same_mem (contextPins.chosen C) C.2,
    fun A => A.same_mem contextPins.bump rfl⟩

omit [Field F] in
theorem Ready.pre {C : ℕ} (B : Ready e g H i h src M rows X orig s)
    (E : Exec (prelude C) s (9+C) t) (mem : t.mem=s.mem) :
    Ready e g H i h src M rows X orig t := by
  apply B.same_mem _ mem
  intro z hz
  apply Rows.saved E z (prelude_saved C z ?_)
  rcases hz with rfl|A|A
  · decide
  · omega
  · omega

omit [Field F] in
theorem image_fit (J : PlacedValid g b q p0 H i (h+1) p d src W) :
    imageAt g q H (2*i+1)+height h*rowWords g q≤workAt g q H := by
  have D := J.base.geom.totalDepth
  have hZ : height h≤2^H := by
    rw [height_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have upper : height h*rowWords g q ≤ imagePitch g q H :=
    (Nat.mul_le_mul_right (rowWords g q) hZ).trans (Nat.le_add_right _ _)
  have step := image_advance g q H (2*i+1)
  apply (Nat.add_le_add_left upper _).trans
  rw [step]
  exact image_mono _ _ _ J.base.geom.childBound

theorem Ready.writes {off len cap lease : ℕ}
    (A : Ready e g H i h src M rows X orig s)
    (C : AnyAllocation e g b bits p0 H) (J : PlacedValid g b q p0 H i (h+1) p d src W)
    (R : ResidualRoom g b q H work)
    (fit : ABI.groupEnd q (workAt g q H) (height h) k cap lease≤workAt g q H+work)
    (Pi : Protected s t) (hO : off+len≤g.packets)
    (T : Footprint s t g q H i h off len
        (ABI.suffix q (workAt g q H) (height h) k) (ABI.groupSpan q (height h) k cap lease)) :
    Ready e g H i h src M rows X orig t := by
  have h₀ : ABI.suffix q (workAt g q H) (height h) k <2^b := by
    have B := fit.trans_lt R.fit
    unfold ABI.groupEnd at B
    omega
  have S := T.outer ABI.prefix_start fit
  refine ⟨Pi.header A.header,Pi.addresses A.addresses,(S.core hO).parent C J A.resident,
    (Pi 163 (by decide) (by decide) (by decide)).trans A.selected,
    fun z lo hi => (Pi z (by omega) (by omega) (by omega)).trans (A.phase z lo hi),
    ABI.row_tape_safe T hO (image_fit J) h₀ A.tape,
    ABI.factor_safe e X T hO (image_fit J) h₀ A.factor⟩

omit [Field F] in
private theorem block_state {ops : List Op} {n : ℕ} (E : Exec (block ops) s n t) :
    t=execute ops s := by
  induction ops generalizing s t n with
  | nil => cases E; rfl
  | cons x xs ih =>
    cases E with
    | seq A B =>
      cases A
      exact ih B

omit [Field F] in
private theorem power_mem (C : ℕ) : (execute (powerOps C) s).mem=s.mem := by
  induction C generalizing s with
  | zero => rfl
  | succ C ih =>
    change (execute (powerOps C) ((Op.alu .mul 184 184 176).exec s)).mem=s.mem
    exact ih

omit [Field F] in
theorem prelude_mem {C n : ℕ} (E : Exec (prelude C) s n t) : t.mem=s.mem := by
  cases E with
  | seq A B =>
    rw [block_state B,power_mem,block_state A]
    rfl

end WMI.Cost.ProfileDriver.Groups

