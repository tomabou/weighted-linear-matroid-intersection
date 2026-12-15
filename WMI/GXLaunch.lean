import WMI.GXRowLayout
import WMI.GXReviseCost

/-!
# Fixed RAM entry for a complete packet row

Input registers are just 100 (arena base), 106 (plane count),
109 (packet count). Orientation is a compile-time constant for each
of the two call sites; no dimensions enter the program text.
-/
namespace WMI.GX.Net.Lane.Stream
open WMI.GX.Bits WMI.RAM

variable {b base w k r : ℕ} {s t : State b}

def launch (side : Bool) : List Op :=
  [.lit 124 1,.alu .add 124 109 124,.alu .mul 124 124 106,
   .alu .add 101 100 124,.alu .add 102 101 124,.alu .add 103 102 124,
   .alu .add 104 103 124,.alu .add 105 104 124,.alu .add 108 105 124,
   if side then .mov 122 106 else .lit 122 0,
   if side then .lit 123 0 else .mov 123 106]

def rowProgram (side : Bool) := Cmd.seq (block (launch side)) rowsCode

def work (r k : ℕ) := 11+clocksRow r k

theorem launch_frame (side : Bool) (s : State b) :
    Preserved s (execute (launch side) s) ∧ (execute (launch side) s).mem = s.mem := by
  constructor
  · intro p hp
    have stepEq {v : Word b} {q : Reg} {u : State b} (hq : 100 ≤ q.val ∧ q.val ≤ 124) :
        (u.put q v).reg p = u.reg p := State.put_ne _ _ (by rintro rfl;omega)
    cases side <;> simp only [launch,execute_cons,execute_nil,Op.exec,ite_true,Bool.false_eq_true,ite_false] <;>
      rw [stepEq (by decide),stepEq (by decide),stepEq (by decide),stepEq (by decide),
        stepEq (by decide),stepEq (by decide),stepEq (by decide),stepEq (by decide),
        stepEq (by decide),stepEq (by decide),stepEq (by decide)]
  · cases side <;> rfl

theorem launch_ready (side : Bool) (fit : endAddr base k w < 2^b)
    (hw : 0 < w) (h₀ : (s.reg 100).val = base)
    (h₁ : (s.reg 106).val = w) (h₂ : (s.reg 109).val = k) :
    Ready (layout side fit) (execute (launch side) s) 0 := by
  have cap : base + 6*span k w + k < 2^b := fit
  have hn : k+1 ≤ span k w := Nat.le_mul_of_pos_right _ hw
  have hbit : 1 < 2^b := by omega
  let size := Bin.eval .mul (Bin.eval .add (s.reg 109) (word b 1)) (s.reg 106)
  have hsize : size.val = span k w := by
    unfold size
    rw [Bin.eval,Bin.eval,h₂,h₁,word_exact hbit,word_exact (show k+1 < 2^b by omega)]
    exact word_exact (b:=b) (show span k w < 2^b by omega)
  have next (x : Word b) (n : ℕ) (hx : x.val = base+n*span k w) (lim : n < 6) :
      (Bin.eval .add x size).val = base+(n+1)*span k w := by
    rw [Bin.eval,hx,hsize,Nat.succ_mul,←Nat.add_assoc]
    exact word_exact (by have := Nat.mul_le_mul_right (span k w) (show n ≤ 5 by omega);omega)
  have p₀ : (s.reg 100).val = base+0*span k w := by simpa using h₀
  have p₁ := next _ 0 p₀ (by decide)
  have p₂ := next _ 1 p₁ (by decide)
  have p₃ := next _ 2 p₂ (by decide)
  have p₄ := next _ 3 p₃ (by decide)
  have p₅ := next _ 4 p₄ (by decide)
  have p₆ := next _ 5 p₅ (by decide)
  have pinit (side : Bool) (u : Reg) : base + (u.val-100)*span k w = (layout side fit).atP 0 u := by
    simp [layout,ptr]
  refine ⟨Nat.zero_le _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases side
    · exact p₀.trans (pinit false 100)
    · exact p₀.trans (pinit true 100)
  · cases side
    · exact p₁.trans (pinit false 101)
    · exact p₁.trans (pinit true 101)
  · cases side
    · exact p₂.trans (pinit false 102)
    · exact p₂.trans (pinit true 102)
  · cases side
    · exact p₃.trans (pinit false 103)
    · exact p₃.trans (pinit true 103)
  · cases side
    · exact p₄.trans (pinit false 104)
    · exact p₄.trans (pinit true 104)
  · cases side
    · exact p₅.trans (pinit false 105)
    · exact p₅.trans (pinit true 105)
  · cases side <;> exact h₁
  · cases side <;> exact p₆
  · cases side <;> exact h₂
  · cases side
    · exact word_exact (Nat.pow_pos (by decide : 0 < 2))
    · exact h₁
  · cases side
    · exact h₁
    · exact word_exact (Nat.pow_pos (by decide : 0 < 2))

theorem row_exec (side : Bool) (fit : endAddr base k (planes r) < 2^b)
    (h₀ : (s.reg 100).val = base) (h₁ : (s.reg 106).val = planes r) (h₂ : (s.reg 109).val = k) :
    let L := layout side fit
    ∃ t : State b, Exec (rowProgram side) s (work r k) t ∧ Preserved s t ∧
      Swept L 0 s t ∧ ∀ j < k, Worked L j s t := by
  have ready := launch_ready side fit (by unfold planes;omega) h₀ h₁ h₂
  obtain ⟨t,e,_,reg,mem,done⟩ := dispatch ready
  obtain ⟨stable,frame⟩ := launch_frame side s
  refine ⟨t,.seq (block_exec (launch side) s) e,fun p hp => (reg _ hp).trans (stable p hp),
    fun a ha => (mem _ ha).trans (congrFun frame a),?_⟩
  intro j hj
  have q := done j (Nat.zero_le _) hj
  unfold Worked Bits.Lane at q ⊢
  rwa [frame] at q

end WMI.GX.Net.Lane.Stream
