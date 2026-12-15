import WMI.PackedTileStep

/-! An axis decision, reset, or advance changes only the scalar loop
registers; no accumulator cells, original matrices or saved values. -/
namespace WMI.Packed.Tile
open WMI.RAM
variable {b n : ℕ} {s t : State b} {G : Axis}

theorem Axis.choose_mem (E : Exec G.choose s n t) : t.mem=s.mem := by
  cases E with
  | seq l r =>
    cases l
    cases r with
    | yes _ body => cases body;rfl
    | no _ body => cases body;rfl

theorem Axis.choose_saves (z : Reg) (hx : z≠G.test) (hy : z≠G.size) :
    Rows.saves z G.choose=true := by
  simp [Axis.choose,Rows.saves,Rows.silent,hx,hy]

theorem Axis.advance_saves (z : Reg) (hx : z≠G.left) (hy : z≠G.offset) :
    Rows.saves z (block G.advance)=true := by
  simp [Axis.advance,block,Rows.saves,Rows.silent,hx,hy]

def CoreRegs : List Reg := [217,222,227,240,241,242,243,244,245,246,247,248]

theorem Axis.core_choose {z : Reg} (hz : z∈CoreRegs) :
    Rows.saves z rowAxis.choose=true ∧ Rows.saves z columnAxis.choose=true ∧
      Rows.saves z depthAxis.choose=true := by
  simp only [CoreRegs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide

theorem Axis.core_advance {z : Reg} (hz : z∈CoreRegs) :
    Rows.saves z (block rowAxis.advance)=true ∧ Rows.saves z (block columnAxis.advance)=true ∧
      Rows.saves z (block depthAxis.advance)=true := by
  simp only [CoreRegs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide

theorem core_start {z : Reg} (hz : z∈CoreRegs) :
    Rows.saves z (block columnStart)=true ∧ Rows.saves z (block depthStart)=true := by
  simp only [CoreRegs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide

theorem Carry.pure {p k w U V C tmp tile lease arch u D : ℕ} {entry : State b}
    (H : Carry entry s p k w U V C tmp tile lease arch u D) (mem : t.mem=s.mem)
    (P : ∀ z∈CoreRegs, t.reg z=s.reg z) :
    Carry entry t p k w U V C tmp tile lease arch u D := by
  have hold (z : Reg) (hz : z∈CoreRegs) := P z hz
  refine ⟨⟨(hold 240 (by decide)).trans H.static.rows,(hold 241 (by decide)).trans H.static.depth,
    (hold 242 (by decide)).trans H.static.cols,(hold 243 (by decide)).trans H.static.left,
    (hold 244 (by decide)).trans H.static.right,(hold 245 (by decide)).trans H.static.result,
    (hold 246 (by decide)).trans H.static.scratch,(hold 247 (by decide)).trans H.static.tile⟩,
    ⟨(hold 217 (by decide)).trans H.pins.row,(hold 222 (by decide)).trans H.pins.col,
    (hold 227 (by decide)).trans H.pins.depth,(hold 248 (by decide)).trans H.pins.save⟩,
    fun z hz => (congrFun mem z).trans (H.mem z hz)⟩

theorem Exact.pure {F : Type} [Field F] {q U V C p k w : ℕ} {enc : F ≃ Fin q}
    {entry : State b} {f : ℕ → ℕ → ℕ}
    (E : Exact enc entry s U V C f p k w) (mem : t.mem=s.mem) :
    Exact enc entry t U V C f p k w := by
  intro l A B L R i j x
  have h := E l A B L R i j x
  unfold hit at h ⊢
  rwa [mem]

theorem Axis.prepared_keep {x m u : ℕ}
    (H : G.Prepared s x m u)
    (O : t.reg G.offset=s.reg G.offset) (L : t.reg G.left=s.reg G.left)
    (C : t.reg G.cap=s.reg G.cap) (S : t.reg G.size=s.reg G.size) :
    G.Prepared t x m u :=
  ⟨⟨O.trans H.cursor.offset,L.trans H.cursor.left,C.trans H.cursor.cap⟩,S.trans H.size⟩

end WMI.Packed.Tile
