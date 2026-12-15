import WMI.PackedTileApply

/-! Memory and metadata refinement for the next tile. Immutable original
operands and archived caller registers are carried through actual writes,
not reconstructed after the solver. -/
namespace WMI.Packed.Tile
open WMI.RAM
variable {F : Type} [Field F] {b q p k w U V C tmp tile lease i j h a d c u D arch : ℕ}
variable {origin s t : State b} {enc : F ≃ Fin q}

def Guarded (s t : State b) (C arch tmp tile lease : ℕ) :=
  ∀ z : Word b, z.val<C ∨ (arch≤z.val ∧ z.val<tmp) ∨ tile+lease≤z.val →
    t.mem z=s.mem z

structure InnerPins (s : State b) (arch u D : ℕ) : Prop where
  row : s.reg 217=word b u
  col : s.reg 222=word b u
  depth : s.reg 227=word b D
  save : s.reg 248=word b arch

structure Carry (origin s : State b) (p k w U V C tmp tile lease arch u D : ℕ) : Prop where
  static : Static s p k w U V C tmp tile
  pins : InnerPins s arch u D
  mem : Guarded origin s C arch tmp tile lease

theorem Carry.regFrame
    (I : Carry origin s p k w U V C tmp tile lease arch u D)
    (M : Guarded s t C arch tmp tile lease) (r : Kept s t) :
    Carry origin t p k w U V C tmp tile lease arch u D := by
  have hi (z : Reg) (hz : 240≤z.val ∧ z.val≤248) : t.reg z=s.reg z := r z (.inr hz)
  refine ⟨⟨(hi 240 (by decide)).trans I.static.rows,(hi 241 (by decide)).trans I.static.depth,
    (hi 242 (by decide)).trans I.static.cols,(hi 243 (by decide)).trans I.static.left,
    (hi 244 (by decide)).trans I.static.right,(hi 245 (by decide)).trans I.static.result,
    (hi 246 (by decide)).trans I.static.scratch,(hi 247 (by decide)).trans I.static.tile⟩,
    ⟨(r 217 (by decide)).trans I.pins.row,(r 222 (by decide)).trans I.pins.col,
    (r 227 (by decide)).trans I.pins.depth,(hi 248 (by decide)).trans I.pins.save⟩,
    fun z hz => (M z hz).trans (I.mem z hz)⟩

theorem foot_guarded (W : WholeRoom b q p k w U V C tmp tile lease)
    (G : Slice p k w i j h a d c) (F : Foot s t i j a c w q C tmp tile lease)
    (archLow : C+p*w*q≤arch) (archHi : arch≤tmp) :
    Guarded s t C arch tmp tile lease := by
  intro z hz
  have lo : C≤tmp := (Nat.le_add_right _ _).trans (archLow.trans archHi)
  have top : tmp+q≤tile+lease := W.padding.trans (Nat.le_add_right _ _)
  have bound (x : ℕ) (hx : x<a) : dest C i j w q+x*(w*q)+c*q≤C+p*w*q := by
    have row := Nat.mul_le_mul_right (w*q) (show i+x+1≤p by have := G.rows;omega)
    have col := Nat.mul_le_mul_right q G.cols
    rw [Nat.succ_mul] at row
    unfold dest
    nlinarith
  apply F z
  · intro x hx
    rcases hz with low|mid|high
    · exact .inl (low.trans_le (by unfold dest;omega))
    · exact .inr ((bound x hx).trans (archLow.trans mid.1))
    · exact .inr ((bound x hx).trans (archLow.trans (archHi.trans ((Nat.le_add_right _ _).trans (top.trans high)))))
  · rcases hz with low|mid|high
    · exact .inl (low.trans_le lo)
    · exact .inl mid.2
    · exact .inr (top.trans high)
  · rcases hz with low|mid|high
    · exact .inl (low.trans_le (lo.trans ((Nat.le_add_right _ _).trans W.padding)))
    · exact .inl (mid.2.trans_le ((Nat.le_add_right _ _).trans W.padding))
    · exact .inr high

omit [Field F] in
theorem preserved_left (W : WholeRoom b q p k w U V C tmp tile lease)
    (M : Guarded origin s C arch tmp tile lease)
    (l : Fin b) (A : Matrix (Fin p) (Fin k) F)
    (data : Call.RowsAt enc origin l U (k*q) A) : Call.RowsAt enc s l U (k*q) A := by
  refine lane_unchanged enc data ?_
  intro x y z
  have h1 := Nat.mul_le_mul_right (k*q) (Nat.succ_le_of_lt x.isLt)
  have h2 := Nat.mul_le_mul_right q (Nat.succ_le_of_lt y.isLt)
  have hv := z.isLt
  rw [Nat.succ_mul] at h1 h2
  have B := W.left
  have low : U+x.val*(k*q)+y.val*q+z.val<C := by nlinarith
  have fit : U+x.val*(k*q)+y.val*q+z.val<2^b := by
    have a := W.guard
    have c := W.padding
    have b := W.space
    omega
  exact M _ (.inl (by rw [word_exact fit];exact low))

omit [Field F] in
theorem preserved_right (W : WholeRoom b q p k w U V C tmp tile lease)
    (M : Guarded origin s C arch tmp tile lease)
    (l : Fin b) (B : Matrix (Fin k) (Fin w) F)
    (data : Call.RowsAt enc origin l V (w*q) B) : Call.RowsAt enc s l V (w*q) B := by
  refine lane_unchanged enc data ?_
  intro x y z
  have h1 := Nat.mul_le_mul_right (w*q) (Nat.succ_le_of_lt x.isLt)
  have h2 := Nat.mul_le_mul_right q (Nat.succ_le_of_lt y.isLt)
  have hv := z.isLt
  rw [Nat.succ_mul] at h1 h2
  have B := W.right
  have low : V+x.val*(w*q)+y.val*q+z.val<C := by nlinarith
  have fit : V+x.val*(w*q)+y.val*q+z.val<2^b := by
    have a := W.guard
    have c := W.padding
    have b := W.space
    omega
  exact M _ (.inl (by rw [word_exact fit];exact low))

end WMI.Packed.Tile
