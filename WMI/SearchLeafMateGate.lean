import WMI.SearchLeafNative
import WMI.Signed

/-! Directed mate classification using the resident signed price words.
There is no guessed/caller-oracle Boolean: the existing signed eligibility
primitive, current matched flag, side, and real-vs-dummy bit determine it. -/
namespace WMI.Search.LeafCursor.MateGate
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.GX
variable {b : ℕ} {s : State b} {l r : Key} {w : Int}
  {matched real side : Bool}

def gate (matched real side : Bool) (w : Int) (l r : Key) : Bool :=
  real && (if side then matched else !matched && decide (l.p-r.p=w-1))

def trim : List Op :=
  [.lit 225 1,.alu .bxor 228 223 225,.alu .band 228 228 227,
   .alu .bxor 229 102 225,.alu .band 228 228 229,
   .alu .band 229 223 102,.alu .bor 101 228 229,.alu .band 101 101 230]
def program : Cmd := .seq (block Signed.eligible) (block trim)

theorem exec (A : Signed.Pair s l r w matched)
    (H : s.reg 102=word b side.toNat) (R : s.reg 230=word b real.toNat)
    (hb : 1<2^b) (hd : Signed.Fits b (l.p-r.p)) (hw : Signed.Fits b (w-1)) :
    let t := execute trim (execute Signed.eligible s)
    Exec program s 13 t ∧ t.mem=s.mem ∧ t.reg 101=word b (gate matched real side w l r).toNat := by
  classical
  let u := execute Signed.eligible s
  intro t
  have A' := Signed.eligible_exact A hb hd hw
  have h0 : 0<2^b := by omega
  have conv : u.reg 227=word b (if Eligible matched w l r then 1 else 0) := by
    have exactVal : (u.reg 227).val≤1 := by
      change (Bin.eval .bor (Bin.eval .eq _ _) (s.reg 223)).val≤1
      rw [A.matched]
      cases matched <;> simp only [Bin.eval] <;> split <;> simp [Nat.mod_eq_of_lt hb]
    by_cases h : Eligible matched w l r
    · rw [ite_eq_left h,←word_round (u.reg 227),A'.2.2.2.mpr h]
    · rw [ite_eq_right h,←word_round (u.reg 227)]
      congr 1
      have n : (u.reg 227).val≠1 := fun E => h (A'.2.2.2.mp E)
      omega
  refine ⟨.seq (block_exec _ _) (block_exec _ _),rfl,?_⟩
  change Bin.eval .band (Bin.eval .bor
    (Bin.eval .band (Bin.eval .band (Bin.eval .bxor (s.reg 223) (word b 1)) (u.reg 227))
      (Bin.eval .bxor (s.reg 102) (word b 1)))
    (Bin.eval .band (s.reg 223) (s.reg 102))) (s.reg 230)=_
  rw [A.matched,conv,H,R]
  cases matched <;> cases real <;> cases side <;>
    by_cases h : l.p-r.p=w-1 <;> simp only [gate,Eligible] <;> simp [h,Bin.eval,Nat.mod_eq_of_lt hb]

end WMI.Search.LeafCursor.MateGate
