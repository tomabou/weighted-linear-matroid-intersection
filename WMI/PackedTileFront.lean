import WMI.PackedTileIssue
import WMI.PackedTileZero

/-! A packed multiplication has a straight native start and return path.
Zero-dimensional products still return the correct strided field-zero
block. In the nonempty case the real three-axis schedule is called. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Walk
variable {F : Type} [Field F] {b q p k w U V C tmp tile : ℕ} {s : State b}
variable (e : F ≃ Fin q)

def nonempty : List Op :=
  [.lit 88 0,.alu .lt 89 88 240,.alu .lt 90 88 241,.alu .band 89 89 90,
   .alu .lt 90 88 242,.alu .band 89 89 90]
def resultRegs (q : ℕ) : List Op :=
  [.mov 149 245,.lit 91 q,.alu .mul 150 242 91]

def runBody (inner : Cmd) : Cmd :=
  .seq (block nonempty) (.branch 89 (stack (issue e inner)) .skip)
def native (inner : Cmd) : Cmd :=
  .seq (Spill.save q) (.seq runtime (.seq (Zero.code e)
    (.seq (runBody e inner) (.seq (block (resultRegs q)) Spill.restore))))

private theorem bit_and (hb : 1<2^b) (u v : Prop) [Decidable u] [Decidable v] :
    Bin.eval .band (word b (if u then 1 else 0)) (word b (if v then 1 else 0))=
      word b (if u∧v then 1 else 0) := by
  rw [Bin.eval]
  by_cases h₁ : u
  · by_cases h₂ : v
    · simp [h₁,h₂,Nat.mod_eq_of_lt hb]
    · simp [h₁,h₂]
  · by_cases h₂ : v <;> simp [h₁,h₂]

theorem nonempty_test (st : Static s p k w U V C tmp tile)
    (hp : p<2^b) (hk : k<2^b) (hw : w<2^b) (hb : 1<2^b) :
    (execute nonempty s).reg 89=word b (if (0<p∧0<k)∧0<w then 1 else 0) := by
  change Bin.eval .band (Bin.eval .band (Bin.eval .lt (word b 0) (s.reg 240))
    (Bin.eval .lt (word b 0) (s.reg 241))) (Bin.eval .lt (word b 0) (s.reg 242))=_
  rw [st.rows,st.depth,st.cols]
  have H (n : ℕ) (h : n<2^b) :
      Bin.eval .lt (word b 0) (word b n)=word b (if 0<n then 1 else 0) := by
    rw [Bin.eval,word_exact h,word_exact (Nat.zero_lt_of_lt hb)]
  rw [H p hp,H k hk,H w hw,bit_and hb,bit_and hb]

theorem return_regs (st : Static s p k w U V C tmp tile) :
    (execute (resultRegs q) s).reg 149=word b C ∧
      (execute (resultRegs q) s).reg 150=word b (w*q) ∧
      (execute (resultRegs q) s).reg 248=s.reg 248 ∧ (execute (resultRegs q) s).mem=s.mem := by
  refine ⟨st.result,?_,rfl,rfl⟩
  change Bin.eval .mul (s.reg 242) (word b q)=_
  rw [st.cols,wMul]

theorem run_body_yes (inner : Cmd) (st : Static s p k w U V C tmp tile)
    (hp : p<2^b) (hk : k<2^b) (hw : w<2^b) (hb : 1<2^b)
    (np : 0<p) (nk : 0<k) (nw : 0<w)
    {t : State b} {ticks : ℕ} (E : Exec (stack (issue e inner)) (execute nonempty s) ticks t) :
    Exec (runBody e inner) s (8+ticks) t := by
  have nz : (execute nonempty s).reg 89≠word b 0 := by
    rw [nonempty_test st hp hk hw hb,ite_eq_left ⟨⟨np,nk⟩,nw⟩]
    exact wNonzero hb (by decide)
  rw [show 8+ticks=nonempty.length+(1+ticks+1) by change _=6+_;omega]
  exact .seq (block_exec _ _) (.yes nz E)

theorem run_body_zero (inner : Cmd) (st : Static s p k w U V C tmp tile)
    (hp : p<2^b) (hk : k<2^b) (hw : w<2^b) (hb : 1<2^b)
    (empty : p=0 ∨ k=0 ∨ w=0) :
    Exec (runBody e inner) s 7 (execute nonempty s) := by
  have hz : (execute nonempty s).reg 89=word b 0 := by
    rw [nonempty_test st hp hk hw hb,ite_eq_right (by omega)]
  exact .seq (block_exec _ _) (.no hz .skip)

end WMI.Packed.Tile
