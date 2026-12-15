import WMI.CostReducedBankPacked
import WMI.CostReducedBankLease

/-! Physical addresses and packet widths for the reduced twin caches.
The original remaining signed-digit counter in r190 is preserved. -/
namespace WMI.Cost.WideOuter.Reduced.PackedBank
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.Cost
noncomputable section

variable {b r k g h : ℕ} {s : State b}

def start : List Op :=
  [.mov 197 190,.lit 201 1,.lit 185 2,.load 203 201,.alu .add 203 203 185,
    .lit 190 1,.alu .shr 188 203 201]
def powers (g h : ℕ) : List Op :=
  AspectGate.power g ++ [.mov 193 185] ++ AspectGate.power h ++ [.mov 194 185]
def stop : List Op := [.mov 195 190,.mov 190 197]
def dimensions (g h : ℕ) : Cmd :=
  .seq (block start) (.seq (block (powers g h)) (.seq Bank.scan (block stop)))
def dimTicks (g h k : ℕ) := 14+g+h+4*(k+2).log2

theorem powers_exact (P : s.reg 203=word b (k+2)) :
    let t := execute (powers g h) s
    t.reg 193=word b (Bank.ptr g k) ∧ t.reg 194=word b (Bank.ptr h k) ∧ t.mem=s.mem ∧
      ∀ j : Reg, j≠185 → j≠193 → j≠194 → t.reg j=s.reg j := by
  intro t
  let a := execute (AspectGate.power g) s
  let v := execute [.mov 193 185] a
  let w := execute (AspectGate.power h) v
  have V : v.reg 203=word b (k+2) :=
    (AspectGate.power_frame _ (by decide : (203:Reg)≠185)).trans P
  have E : t=execute [.mov 194 185] w := by
    unfold t powers w v a
    simp only [execute_append]
  rw [E]
  refine ⟨?_,AspectGate.power_exact _ V,?_,?_⟩
  · change w.reg 193=_
    rw [show w.reg 193=v.reg 193 from AspectGate.power_frame _ (by decide)]
    exact AspectGate.power_exact _ P
  · exact (AspectGate.power_mem h (s:=v)).trans (AspectGate.power_mem g (s:=s))
  · intro j a' l r'
    rw [show (execute [.mov 194 185] w).reg j=w.reg j from State.put_ne _ _ r',
      show w.reg j=v.reg j from AspectGate.power_frame _ a',
      show v.reg j=a.reg j from State.put_ne _ _ l,
      show a.reg j=s.reg j from AspectGate.power_frame _ a']

theorem dimensions_exec (g h : ℕ) (B : s.mem (word b 1)=word b k)
    (H : k+2<2^b) (hb : 1<b) :
    ∃ t, Exec (dimensions g h) s (dimTicks g h k) t ∧
      t.reg 193=word b (Bank.ptr g k) ∧ t.reg 194=word b (Bank.ptr h k) ∧
      t.reg 195=word b (logUnit k) ∧ t.mem=s.mem ∧
      (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  let a := execute start s
  let v := execute (powers g h) a
  have A : a.reg 203=word b (k+2) := by
    change Bin.eval .add (s.mem (word b 1)) (word b 2)=_
    rw [B,wAdd]
  obtain ⟨l,r',M,S⟩ := powers_exact (g:=g) (h:=h) A
  have T : Counter.Scanning v (k+2) 1 := by
    refine ⟨S 190 (by decide) (by decide) (by decide),S 201 (by decide) (by decide) (by decide),?_⟩
    rw [S 188 (by decide) (by decide) (by decide)]
    change Bin.eval .shr (a.reg 203) (word b 1)=_
    rw [A,Bin.eval,word_exact (by omega : 1<2^b),ite_eq_left hb,word_exact H,
      Nat.shiftRight_eq_div_pow,Nat.pow_one]
  obtain ⟨u,E,K,mem⟩ := Counter.scan T hb H
  have cost : (powers g h).length=g+h+4 := by
    simp only [powers,List.length_append,List.length_cons,List.length_nil,AspectGate.power_length]
    omega
  have H' : dimTicks g h k = 7+((powers g h).length+((4*(k+2).log2+1)+2)) := by
    unfold dimTicks;rw [cost];omega
  refine ⟨execute stop u,?_,?_,?_,?_,mem.trans M,?_,?_,?_⟩
  · rw [H']
    exact .seq (block_exec _ _) (.seq (block_exec _ _) (.seq E (block_exec _ _)))
  · exact (Rows.saved E 193 (by decide)).trans l
  · exact (Rows.saved E 194 (by decide)).trans r'
  · change u.reg 190=_
    rw [K,Nat.add_comm]
    rfl
  · exact (Rows.saved E 197 (by decide)).trans (S 197 (by decide) (by decide) (by decide))
  · exact (Rows.saved E 191 (by decide)).trans (S 191 (by decide) (by decide) (by decide))
  · exact (Rows.saved E 192 (by decide)).trans (S 192 (by decide) (by decide) (by decide))

end
end WMI.Cost.WideOuter.Reduced.PackedBank
