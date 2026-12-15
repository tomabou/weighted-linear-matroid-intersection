import WMI.GXInitSlots

/-!
# Fresh pending bitmaps from explicit range lengths

The last word may contain fewer than b live positions. A shift by
at least b returns zero, so the same expression creates both a
full and a partial bitmap. The machine never examines unused slots.
-/
namespace WMI.GX.Net.Physical.Book.Link.Pending
open WMI.RAM WMI.GX.Bits WMI.Packed.Rows Lane Lane.Stream

variable {E K : Type} {r b p n k : ℕ} {s t : State b} {g : Book E K r b} {a : Bank}

def mask (u one : Word b) := Bin.eval .sub (Bin.eval .shl one u) one

theorem mask_bit {u one : Word b} (ho : one.val = 1) (i : Fin b) :
    bit (mask u one) i = true ↔ i.val < u.val := by
  have hi := i.isLt
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  by_cases lt : u.val < b
  · have hl := Nat.pow_lt_pow_right (a:=2) (by decide) lt
    have h₀ : 0 < 2^u.val := Nat.pow_pos (by decide)
    simp only [mask,bit,Bin.eval,ho,ite_eq_left lt,Nat.one_shiftLeft,word_exact hl]
    rw [show 2^u.val+2^b-1 = 2^u.val-1+2^b by omega,word_val,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  · simp only [mask,bit,Bin.eval,ho,ite_eq_right lt,word_exact hb,Nat.zero_add]
    rw [word_exact (by omega),Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega

def line : List Op := [
  .alu .shl 68 66 65,.alu .sub 68 68 66,.store 63 68,.alu .add 63 63 67,
  .alu .sub 64 64 66,.alu .lt 69 136 65,.alu .sub 65 65 136,.alu .mul 65 65 69]
def loop := Cmd.loop 64 (block line)

structure Ports (s : State b) (p k n : ℕ) : Prop where
  addr : (s.reg 63).val = p
  count : (s.reg 64).val = k
  rem : (s.reg 65).val = n
  one : (s.reg 66).val = 1
  two : (s.reg 67).val = 2
  bits : (s.reg 136).val = b
  room : p+2*k < 2^b

theorem Ports.tail (h : Ports s p (k+1) n) : Ports (execute line s) (p+2) k (n-b) := by
  have hs := h.room
  have hn : n < 2^b := h.rem ▸ (s.reg 65).isLt
  refine ⟨?_,?_,?_,h.one,h.two,h.bits,by omega⟩
  · change (Bin.eval .add (s.reg 63) (s.reg 67)).val = _
    rw [Bin.eval,h.addr,h.two,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 64) (s.reg 66)).val = _
    rw [Bin.eval,h.count,h.one,word_val,show k+1+2^b-1=k+2^b by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · change (Bin.eval .mul (Bin.eval .sub (s.reg 65) (s.reg 136))
      (Bin.eval .lt (s.reg 136) (s.reg 65))).val = _
    simp only [Bin.eval,h.rem,h.bits]
    split
    next ht =>
      rw [word_exact (by omega : 1 < 2^b),Nat.mul_one,word_round,
        show n+2^b-b=n-b+2^b by omega,word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    next ht =>
      rw [word_val (n:=0),Nat.zero_mod,Nat.mul_zero,word_val,Nat.zero_mod]
      omega

def Fresh (s : State b) (p k n : ℕ) :=
  ∀ j < k, ∀ i : Fin b, bit (s.mem (word b (p+2*j))) i = true ↔ j*b+i.val < n

theorem write (s : State b) (x : Word b) :
    (execute line s).mem x =
      if x = s.reg 63 then mask (s.reg 65) (s.reg 66) else s.mem x := rfl

theorem fill (h : Ports s p k n) :
    ∃ t, Exec loop s (10*k+1) t ∧ Fresh t p k n ∧
      (∀ j : Reg, j.val < 63 ∨ 69 < j.val → t.reg j = s.reg j) ∧
      ∀ x : Word b, x.val < p ∨ p+2*k ≤ x.val → t.mem x = s.mem x := by
  induction k generalizing s p n with
  | zero =>
    have hz : s.reg 64 = word b 0 := by rw [←h.count,word_round]
    exact ⟨s,.stop hz,by simp [Fresh],fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    have ne : s.reg 64 ≠ word b 0 := by
      intro he
      have := h.count
      rw [he,word_val,Nat.zero_mod] at this
      omega
    have hp := h.addr
    have hs := h.room
    obtain ⟨t,e,l,_,fr⟩ := ih h.tail
    have run : Exec loop s (10*(k+1)+1) t := by
      rw [show 10*(k+1)+1=1+line.length+1+(10*k+1) by
        have : line.length=8 := rfl;omega]
      exact .more ne (block_exec _ _) e
    refine ⟨t,run,?_,?_,?_⟩
    · intro j hj i
      cases j with
      | zero =>
        rw [Nat.mul_zero,Nat.add_zero,Nat.zero_mul,Nat.zero_add,fr _ (by
          rw [word_exact (by omega)];omega),write,ite_eq_left (by rw [←hp,word_round]),
          mask_bit h.one]
        rw [h.rem]
      | succ j =>
        rw [show p+2*(j+1)=p+2+2*j by omega,l _ (by omega),Nat.succ_mul]
        omega
    · intro j hj
      have nt (u : Reg) (hu : 63 ≤ u.val ∧ u.val ≤ 69) : j ≠ u := by rintro rfl;omega
      apply saved run
      simp [saves,silent,loop,block,line,nt 63 (by decide),nt 64 (by decide),nt 65 (by decide),
        nt 68 (by decide),nt 69 (by decide)]
    · intro x hx
      rw [fr _ (by omega),write,ite_eq_right (by rintro rfl;omega)]

def init (a : Bank) : List Op := [
  .mov 63 (Select.bitmap a),.mov 64 (Select.packetsReg a),
  .mov 65 (if a.2 then 140 else 102),.lit 66 1,.lit 67 2]
def one (a : Bank) := Cmd.seq (block (init a)) loop

structure Header (g : Book E K r b) (s : State b) : Prop where
  fits : g.Fit
  ports : Select.Header g s
  rank : s.reg 102 = word b r
  size : s.reg 140 = word b g.labels.length

theorem Header.use (h : Header g s) (a : Bank) : Ports (execute (init a) s)
    (g.work a) (g.count a) (g.group a).length := by
  have hs := g.work_fit a h.fits
  have ht := g.ends a
  have hf := h.fits
  unfold output at ht
  unfold Fit limit room at hf
  refine ⟨?_,?_,?_,word_exact (by omega),word_exact (by omega),?_,by omega⟩
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.ports.start _
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.ports.count _
  · rw [g.group_size]
    have hr : (s.reg 102).val = r := by rw [h.rank,word_exact (by omega)]
    have hn : (s.reg 140).val = g.labels.length := by rw [h.size,word_exact (by omega)]
    rcases a with ⟨i,j⟩;cases i <;> cases j <;> first | exact hr | exact hn
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.ports.bits

theorem bank (h : Header g s) (a : Bank) :
    ∃ t, Exec (one a) s (10*g.count a+6) t ∧ g.Live a t ∅ ∧
      (∀ j : Reg, j.val < 63 ∨ 69 < j.val → t.reg j = s.reg j) ∧
      ∀ x : Word b, ¬g.memory a x → t.mem x = s.mem x := by
  obtain ⟨t,e,hl,_,fm⟩ := fill (h.use a)
  have ex : Exec (one a) s (10*g.count a+6) t := by
    rw [show 10*g.count a+6 = (init a).length + (10*g.count a+1) by
      have : (init a).length=5 := rfl;omega]
    exact .seq (block_exec _ _) e
  refine ⟨t,ex,?_,?_,?_⟩
  · intro j hj i
    rw [hl _ hj]
    unfold Front.slot
    constructor
    · intro hv
      exact ⟨_,List.getElem?_eq_getElem hv,by simp⟩
    · rintro ⟨v,hv,_⟩
      by_contra! hn;rw [List.getElem?_eq_none hn] at hv;contradiction
  · intro j hj
    have nt (u : Reg) (hu : 63 ≤ u.val ∧ u.val ≤ 69) : j ≠ u := by rintro rfl;omega
    apply saved ex
    simp [saves,silent,one,loop,block,line,init,nt 63 (by decide),nt 64 (by decide),
      nt 65 (by decide),nt 66 (by decide),nt 67 (by decide),nt 68 (by decide),nt 69 (by decide)]
  · intro x hx
    have he := g.ends a
    unfold output at he
    unfold memory at hx
    exact fm _ (by omega)

end WMI.GX.Net.Physical.Book.Link.Pending
