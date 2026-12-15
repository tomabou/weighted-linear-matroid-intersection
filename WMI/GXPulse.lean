import WMI.GXLaunchWave

/-!
# One threshold-machine instruction cycle

Register 57 is remaining fuel, 58 is the loop guard, 88 the
threshold and 89 the sentinel.  The guard is recomputed from both
remaining fuel and threshold; only a complete empty scan increments
the threshold.  The condition register 138 comes from the selector.
-/
namespace WMI.GX.Net.Physical.Book.Dispatch
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Search.Lanes Desc Lane Lane.Stream

variable {E K : Type} {r b n p Δ : ℕ} {g : Book E K r b} {s t z : State b}

def tick : List Op := [.lit 59 0,.alu .eq 59 138 59,.alu .add 88 88 59,
  .lit 59 1,.alu .sub 57 57 59,.alu .lt 58 88 89,.alu .mul 58 57 58]
def cycle := Cmd.seq pick (.seq (sequence Select.banks) (block tick))
def programWave := Cmd.loop 58 cycle

structure Limit (s : State b) (r n p : ℕ) : Prop where
  fuel : (s.reg 57).val = n
  stop : (s.reg 89).val = 5*r+1
  guard : s.reg 58 ≠ word b 0 ↔ 0 < n ∧ p < 5*r+1

theorem Limit.keep (h : Limit s r n p) (fr : Kept s t) : Limit t r n p := by
  refine ⟨?_,?_,?_⟩
  · rw [fr _ (by unfold Fixed;decide),h.fuel]
  · rw [fr _ (by unfold Fixed;decide),h.stop]
  · rw [fr _ (by unfold Fixed;decide),h.guard]

def sync (s : State b) := if s.reg 138 = word b 0 then 1 else 0

theorem tick_valid (h : Limit s r (n+1) p) (time : (s.reg 88).val = p) (lt : p < 5*r+1) :
    let t := execute tick s
    (t.reg 88).val = p+sync s ∧ Limit t r n (p+sync s) := by
  intro t
  have cap : 5*r+1 < 2^b := h.stop ▸ (s.reg 89).isLt
  have bit : 1 < 2^b := by omega
  have small : sync s ≤ 1 := by unfold sync;split <;> omega
  have time' : (t.reg 88).val = p+sync s := by
    change (Bin.eval .add (s.reg 88) (Bin.eval .eq (s.reg 138) (word b 0))).val = _
    have eq : Bin.eval .eq (s.reg 138) (word b 0) = word b (sync s) := by
      simp only [Bin.eval,sync,Fin.ext_iff]
    rw [Bin.eval,time,eq,word_exact (by omega : sync s < 2^b),word_exact (by omega)]
  have fn : n+1 < 2^b := h.fuel ▸ (s.reg 57).isLt
  have fuel : (t.reg 57).val = n := by
    change (Bin.eval .sub (s.reg 57) (word b 1)).val = _
    rw [Bin.eval,h.fuel,word_exact bit,word_val,show n+1+2^b-1=n+2^b by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have he : t.reg 58 = Bin.eval .mul (t.reg 57) (Bin.eval .lt (t.reg 88) (s.reg 89)) := rfl
  refine ⟨time',⟨fuel,h.stop,?_⟩⟩
  rw [he,Bin.eval,fuel,Bin.eval,time',h.stop]
  split
  next hh =>
    rw [word_exact bit,Nat.mul_one,ne_eq,Fin.ext_iff,word_exact (by omega),word_val,Nat.zero_mod]
    omega
  next hh => simp [hh]

def CoreReg (i : Reg) :=
  17 < i.val ∧ i.val < 57 ∨ 59 < i.val ∧ i.val < 63 ∨ 76 < i.val ∧ i.val < 88 ∨
  i.val = 89 ∨ i.val = 99 ∨ 138 < i.val ∧ i.val < 220 ∨ 223 < i.val
def Pinned (s t : State b) := ∀ i, CoreReg i → t.reg i = s.reg i

theorem Pinned.trans (h : Pinned s t) (k : Pinned t z) : Pinned s z :=
  fun _ hi => (k _ hi).trans (h _ hi)

theorem tick_frame (s : State b) (i : Reg)
    (hi : (i.val < 57 ∨ 59 < i.val) ∧ i.val ≠ 88) : (execute tick s).reg i = s.reg i := by
  have ne (j : Reg) (hj : 57 ≤ j.val ∧ j.val ≤ 59 ∨ j.val = 88) : i ≠ j := by
    rintro rfl;omega
  apply WMI.Packed.Rows.saved (block_exec _ _)
  simp [WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,block,tick,
    ne 57 (by decide),ne 58 (by decide),ne 59 (by decide),ne 88 (by decide)]

theorem tick_header (h : Select.Header g s) : Select.Header g (execute tick s) := by
  refine ⟨h.big,h.stride,?_,?_,?_,h.width,h.bits,h.time⟩
  · rintro ⟨i,j⟩;cases i <;> cases j <;> exact h.data _
  · rintro ⟨i,j⟩;cases i <;> cases j <;> exact h.start _
  · rintro ⟨i,j⟩;cases i <;> cases j <;> exact h.count _

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r}
variable {m : Wave.Mark (V E r)}

theorem tick_deck (h : Deck g q X Y s) : Deck g q X Y (execute tick s) := by
  have eq (a j) : addr (execute tick s) a j = addr s a j := by
    rw [addr,addr,tick_frame _ _ (by have := table_bnd a;omega)]
  refine ⟨fun a => ?_,fun a j hj => ?_,?_⟩
  · rw [tick_frame _ _ (by have := stream_bnd a;omega),h.output]
  · rw [eq];exact h.low a j hj
  · intro a j v hv
    have hj : j < (g.group a).length := by
      by_contra! hn;rw [List.getElem?_eq_none hn] at hv;contradiction
    rw [eq]
    exact (h.cards _ _ _ hv).keep (Still.of_mem rfl) (h.low _ _ hj)

variable [DecidableEq K]

def charge (g : Book E K r b) (q : c.At) (vs : List (V E r)) :=
  scanCost g vs.length + budget g q vs + 21

theorem pulse (net : Network g q X Y Δ) (h : Running g q X Y s m)
    (lim : Limit s r (n+1) m.time) (ht : m.time < 5*r+1)
    (cap : ∀ w, m.label w ≤ 5*r+1) :
    ∃ k t, Exec cycle s k t ∧ k+2 ≤ charge g q (Wave.front (order g.left g.right g.labels) m) ∧
      Pinned s t ∧ Outer g s t ∧ Running g q X Y t (next g q X Y m) ∧
      Limit t r n (next g q X Y m).time := by
  obtain ⟨u,e,fr,ou,core,deck,clock,issued,flag⟩ := choose h ht.le
  obtain ⟨k,z,et,hk,reg,st,img,live⟩ := run net deck clock cap core issued
  have frame : Kept s z := fr.trans (fun i hi =>
    reg i (by unfold Fixed at hi;unfold Safe;omega))
  have sig : z.reg 138 ≠ word b 0 ↔ Wave.front (order g.left g.right g.labels) m ≠ [] := by
    rw [reg _ (by unfold Safe;decide),flag]
  have time : (z.reg 88).val = m.time := by rw [frame _ (by unfold Fixed;decide),h.time]
  obtain ⟨time',lim'⟩ := tick_valid (lim.keep frame) time ht
  have he : m.time + sync z = (next g q X Y m).time := by
    have eq : z.reg 138 = word b 0 ↔ Wave.front (order g.left g.right g.labels) m = [] :=
      not_iff_not.mp sig
    simp only [sync,eq,next]
    split <;> rfl
  rw [he] at time' lim'
  refine ⟨_,execute tick z,.seq e (.seq et (block_exec _ _)),?_,?_,?_,
    ⟨h.fits,tick_header (header core.header reg),tick_deck (deck.keep reg st),time',img,live⟩,lim'⟩
  · have len : tick.length = 7 := rfl
    unfold charge
    omega
  · intro i hi
    unfold CoreReg at hi
    rw [tick_frame _ _ (by omega),frame _ (by unfold Fixed;omega)]
  · apply ou.trans
    intro x hx
    exact st x (hx.imp id (fun h => .inl ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans h))))

end WMI.GX.Net.Physical.Book.Dispatch
