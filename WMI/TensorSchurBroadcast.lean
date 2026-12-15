import WMI.PackedDispatch
import WMI.TensorResidualInverse

/-! Broadcast the actual scalar Schur coefficients into every lane of the
left operand of one fast rectangular product. The coefficient slab remains
unchanged and the output is already in the callable multiplier's ABI. -/
namespace WMI.TensorPrune.SchurBroadcast
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q m k src dst : ℕ} {s : State b}

def setup : List Op :=
  [.mov 30 117,.mov 31 118,.alu .mul 32 119 120,.lit 34 0,.lit 35 1]
def code (q : ℕ) : Cmd := .seq (block setup) (Broadcast.fill true q)

omit [Field F] in
theorem exec (e : F ≃ Fin q) (A : Matrix (Fin m) (Fin k) F)
    (hS : s.reg 117=word b src) (hD : s.reg 118=word b dst)
    (hM : s.reg 119=word b m) (hK : s.reg 120=word b k)
    (hA : Broadcast.Raw e s src A)
    (sep : src+m*k≤dst) (hf : dst+(m*k)*q≤2^b)
    (hn : m*k<2^b) (hq : q<2^b) :
    ∃ t, Exec (code q) s (5+Broadcast.ticks q (m*k)) t ∧
      Load.Outside s t dst ((m*k)*q) ∧
      ∀ l : Fin b, Call.RowsAt e t l dst (k*q) A := by
  let u := execute setup s
  have hArgs : Broadcast.Ready u src dst (m*k) := by
    refine ⟨hS,hD,?_,rfl,rfl⟩
    change Bin.eval .mul (s.reg 119) (s.reg 120)=_
    rw [hM,hK,wMul]
  obtain ⟨t,he,_,ho,hh⟩ := Broadcast.fill_exec true hArgs (fun _ => sep) hf hn hq
  have um : u.mem=s.mem := rfl
  refine ⟨t,.seq (block_exec _ _) he,ho,?_⟩
  intro l i j x
  have hm := Nat.mul_le_mul_right k (show i.val+1≤m from i.isLt)
  rw [Nat.succ_mul] at hm
  have hj := j.isLt
  have bit := hh (i.val*k+j.val) (by omega) (e x).val (e x).isLt l
  simp only [Broadcast.entry,ite_true,um,hA i j] at bit
  unfold hit
  rw [show slot (Image.codec e) (word b (dst+i.val*(k*q)+j.val*q)) x =
      word b (dst+(i.val*k+j.val)*q+(e x).val) from by
    change Bin.eval .add (word b _) (word b _) = _
    rw [wAdd,show (Image.codec e).index x = (e x).val from rfl]
    congr 1
    ring]
  rw [bit]
  constructor
  · intro E
    have hEq := congrArg Fin.val E
    rw [word_exact ((e (A i j)).isLt.trans hq),word_exact ((e x).isLt.trans hq)] at hEq
    exact (e.injective (Fin.ext hEq)).symm
  · intro E
    rw [E]

end WMI.TensorPrune.SchurBroadcast
