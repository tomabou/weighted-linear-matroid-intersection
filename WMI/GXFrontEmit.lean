import WMI.GXFrontImage
import WMI.SearchLanes
import WMI.PackedRows

/-!
# Frontier select on a packet with an offset

The same power-of-two bisection as the split search. The one extra
operation just before the store adds register 100 to the lane number.
The offset register survives the loop.
-/
namespace WMI.GX.Bits.Front.Emit
open WMI.RAM WMI.Search.Lanes WMI.Packed.Rows
variable {b k off : ℕ} {s t : State b}

def send : List Op :=
  [.alu .shl 16 15 14,.alu .bxor 0 0 16,.alu .add 14 100 14,.store 2 14,.alu .add 2 2 15]
def item := Cmd.seq (block WMI.Search.Lanes.setup) (.seq (.loop 13 (block bisect)) (block send))
def packet := Cmd.loop 0 item

theorem stable (j : Reg) (hj : 17 < j.val) : saves j item = true := by
  have ne (k : Reg) (h : k.val ≤ 17) : j ≠ k := by rintro rfl;omega
  simp [saves,silent,item,block,WMI.Search.Lanes.setup,bisect,send,
    ne 0 (by decide),ne 2 (by decide),ne 12 (by decide),ne 13 (by decide),ne 14 (by decide),
    ne 15 (by decide),ne 16 (by decide),ne 17 (by decide)]

theorem first (s : State b) (j d : ℕ) (hw : 1 < b) (left : First (s.reg 0) j)
    (stride : (s.reg 1).val = 2^d) (fit : 2^d < b) (window : j < 2^d*2)
    (offset : (s.reg 100).val = off) (space : (s.reg 2).val + 1 < 2^b) :
    ∃ t, Exec item s (9*(d+1)+10) t ∧
      t.reg 0 = eraseBit (s.reg 0) j ∧ t.reg 1 = s.reg 1 ∧
      (t.reg 2).val = (s.reg 2).val + 1 ∧
      t.mem (s.reg 2) = word b (off+j) ∧
      ∀ p, p ≠ s.reg 2 → t.mem p = s.mem p := by
  let u := execute WMI.Search.Lanes.setup s
  have hw1 : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  have init : (u.reg 15).val = 1 ∧ (u.reg 14).val = 0 := by
    simp [u,WMI.Search.Lanes.setup,Op.exec,State.put,Nat.mod_eq_of_lt hw1]
  have hu : (u.reg 13).val = 2^d := stride
  have hj := left.bound
  obtain ⟨v,e,hv,idx⟩ := locate u j d hw init.1 left (by rw [init.2];omega) hu fit window
  rw [init.2,Nat.zero_add] at idx
  have h0 : v.reg 0 = s.reg 0 := hv.mask
  have h1 : v.reg 1 = s.reg 1 := hv.stride
  have h2 : v.reg 2 = s.reg 2 := hv.cursor
  have h15 : (v.reg 15).val = 1 := (congrArg Fin.val hv.one).trans init.1
  have h100 : (v.reg 100).val = off := (congrArg Fin.val
    (saved e 100 (by decide))).trans offset
  have hm : v.mem = s.mem := hv.mem
  have hval : Bin.eval .add (v.reg 100) (v.reg 14) = word b (off+j) := by
    rw [Bin.eval,h100,idx]
  rw [show 9*(d+1)+10 = WMI.Search.Lanes.setup.length + (9*(d+1)+1 + send.length) by
    change 9*(d+1)+10 = 4+(9*(d+1)+1+5);omega]
  refine ⟨execute send v,.seq (block_exec _ _) (.seq e (block_exec _ _)),?_⟩
  have he : (Bin.eval .shl (v.reg 15) (v.reg 14)).val = 2^j := by
    rw [Bin.eval,idx,h15,ite_eq_left hj,Nat.shiftLeft_eq,Nat.one_mul,
      word_exact (Nat.pow_lt_pow_right (by decide) hj)]
  simp [send,Op.exec,State.put,State.write,h0,h1,h2,hm,hval]
  refine ⟨?_,?_,?_⟩
  · rw [Bin.eval,he];rfl
  · rw [Bin.eval,h15,word_exact space]
  · intro p h hp;exact False.elim (h hp)

theorem report (s : State b) (js : List ℕ) (d : ℕ)
    (hw : 1 < b) (mask : Occupied (s.reg 0) js)
    (stride : (s.reg 1).val = 2^d) (fit : 2^d < b) (window : b ≤ 2^d*2)
    (offset : (s.reg 100).val = off)
    (space : (s.reg 2).val + js.length < 2^b) :
    ∃ t, Exec packet s (js.length * (9*(d+1)+12)+1) t ∧
      t.reg 1 = s.reg 1 ∧ (t.reg 2).val = (s.reg 2).val + js.length ∧
      Written t (s.reg 2).val (js.map (off+·)) ∧
      ∀ p : Word b, p.val < (s.reg 2).val ∨ (t.reg 2).val ≤ p.val → t.mem p = s.mem p := by
  induction js generalizing s with
  | nil =>
    have zero : s.reg 0 = word b 0 := by
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      have hz : (s.reg 0).val.testBit i ≠ true := fun h => by
        have := (mask.bit i).mp h
        contradiction
      simp [hz]
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact ⟨s,.stop zero,rfl,rfl,trivial,fun _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨f,rest⟩ := mask.cons
    have h := f.bound
    rw [List.length_cons] at space ⊢
    obtain ⟨u,e,erased,save,cursor,wrote,frame⟩ :=
      first s j d hw f stride fit (by omega) offset (by omega)
    rw [←erased] at rest
    obtain ⟨t,e',save',cursor',wrote',frame'⟩ := ih u rest (by rw [save,stride])
      (by rw [saved e 100 (stable _ (by decide)),offset]) (by omega)
    have nz : s.reg 0 ≠ word b 0 := by
      intro eq
      have bit := f.1
      simp [eq] at bit
    refine ⟨t,?_,save'.trans save,by omega,?_,?_⟩
    · rw [show (js.length+1)*(9*(d+1)+12)+1 =
        1+(9*(d+1)+10)+1+(js.length*(9*(d+1)+12)+1) by
        rw [Nat.succ_mul];omega]
      exact .more nz e e'
    · rw [List.map_cons,Written,word_round,frame' _ (.inl (by omega)),←cursor]
      exact ⟨wrote,wrote'⟩
    · intro p hp
      have ne : p ≠ s.reg 2 := by intro eq;subst p;omega
      exact (frame' p (by omega)).trans (frame _ ne)

end WMI.GX.Bits.Front.Emit
