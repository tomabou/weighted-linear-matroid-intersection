import WMI.GXPreflightData
import WMI.SearchCutoffFull
import WMI.SearchTrialLease
import WMI.CostReducedBankView

/-! # Rank-sort and cutoff pins from the two live header words -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

def high (j : Reg) := Trials.shield j ∨ j=90 ∨ j=91 ∨ j=220 ∨ j=222 ∨ j=223

def lease (lo C : ℕ) := lo+28*C
def sorted (lo C : ℕ) := lo+8*C
def mid (lo C : ℕ) := lo+18*C
def tokens (lo C : ℕ) := lo+26*C

structure Args (s : State b) (lo start stride : ℕ) : Prop where
  base : s.reg 220=word b lo
  head : s.reg 222=word b start
  step : s.reg 223=word b stride

/-- The logical inverse bases, deliberately independent of the
physical inverse header currently driving the search kernel. -/
def set : List Op :=
  [.alu .add 240 203 204,.alu .add 240 207 240,
   .alu .add 239 203 204,.alu .add 240 240 239,.alu .add 240 240 239,
   .alu .add 241 91 91,.lit 242 8,.alu .mul 242 242 91,.alu .add 242 220 242,
   .mov 243 101,.alu .add 244 243 241,.mov 245 102,
   .lit 221 18,.alu .mul 221 221 91,.alu .add 221 220 221,.mov 246 221,
   .mov 247 222,.mov 248 223,
   .lit 224 26,.alu .mul 224 224 91,.alu .add 224 220 224,.mov 91 217]

def setup : List Op := [.mov 217 91] ++ SlotsInit.select false ++ set

variable {start stride : ℕ}

theorem pin (U : Stored u B s f) (A : Args s lo start stride) :
    let t := execute setup s
    let C := Seed.cols r n
    Cuts.FromRank.Header t (keybase r n) (sorted lo C) (es u f).length
      (SlotsInit.inv false r n) (SlotsInit.inv true r n) r (mid lo C) start stride ∧
    t.reg 224=word b (tokens lo C) ∧ t.reg 221=word b (mid lo C) ∧
    t.mem=s.mem ∧ ∀ j, high j → t.reg j=s.reg j := by
  let v := execute [.mov 217 91] s
  let w := execute (SlotsInit.select false) v
  have add : Bin.eval .add (w.reg 203) (w.reg 204)=word b (n+r) := by
    change Bin.eval .add (s.mem (word b 0)) (s.mem (word b 1))=_
    rw [U.rows,U.cols,wAdd,Nat.add_comm]
  have mem : w.reg 207=word b (Cold.scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))=_
    rw [U.rows,U.cols,wMul,wAdd,wAdd,wAdd];rfl
  have sel := WideOuter.Reduced.slot_addresses (s:=v) false U.rows U.cols
  have inv : w.reg 101=word b (SlotsInit.inv false r n) := sel.2.1
  have count : w.reg 91=word b (Seed.cols r n) := sel.2.2.2.1
  have base : w.reg 220=word b lo := A.base
  intro t C
  have eq : t=execute set w := by rw [show t=execute setup s from rfl,setup,execute_append,execute_append]
  have offset (m : ℕ) : Bin.eval .add (w.reg 220) (Bin.eval .mul (word b m) (w.reg 91)) =
      word b (lo+m*C) := by rw [base,count,wMul,wAdd]
  have y : t.reg 221=word b (mid lo C) := by rw [eq];exact offset 18
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,y,?_,?_⟩
  · rw [eq]
    change Bin.eval .add (Bin.eval .add
      (Bin.eval .add (w.reg 207) (Bin.eval .add (w.reg 203) (w.reg 204)))
      (Bin.eval .add (w.reg 203) (w.reg 204))) (Bin.eval .add (w.reg 203) (w.reg 204))=_
    rw [mem,add,wAdd,wAdd,wAdd];rfl
  · rw [eq,U.length]
    change Bin.eval .add (w.reg 91) (w.reg 91)=_
    rw [count,wAdd,two_mul]
  · rw [eq];exact offset 8
  · rw [eq];exact inv
  · rw [eq]
    change Bin.eval .add (w.reg 101) (Bin.eval .add (w.reg 91) (w.reg 91))=_
    rw [inv,count,wAdd,wAdd]
    congr 1
    simp [SlotsInit.inv,SlotsInit.index];omega
  · rw [eq];exact sel.2.2.1
  · exact y
  · exact A.head
  · exact A.step
  · rw [eq];exact offset 26
  · rfl
  · intro j hj
    by_cases he : j=91
    · subst j;rfl
    apply Rank.frame (block_exec setup s)
      (f:=fun d => decide (91≤d.val ∧ d.val≤112 ∨ 200≤d.val ∧ d.val≤217 ∨
        d.val=221 ∨ d.val=224 ∨ 239≤d.val)) (by decide)
    unfold high Trials.shield at hj
    simp only [Fin.ext_iff] at hj he
    simp only [decide_eq_false_iff_not]
    omega

end WMI.PivotCache.Rebase.Register.Preflight
