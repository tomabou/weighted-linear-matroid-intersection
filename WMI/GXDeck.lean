import WMI.GXAction

/-!
# Outer register allocation for the activation lists

Four low-memory descriptor bases and four work-stream addresses
survive every wave. The packet operations only use temporary
registers. Neither the activation streams nor any old target value
is included in a descriptor.
-/
namespace WMI.GX.Net.Physical.Book.Dispatch
open WMI.RAM WMI.Packed.Rows WMI.GX.Bits WMI.GX.Dist WMI.Search.Lanes
open Desc

variable {E K : Type} {r b n p j : ℕ} {g : Book E K r b} {s t z : State b} {a : Bank}

def table : Bank → Reg
  | (false,false) => 80
  | (false,true) => 81
  | (true,false) => 82
  | (true,true) => 83

def stream : Bank → Reg
  | (false,false) => 84
  | (false,true) => 85
  | (true,false) => 86
  | (true,true) => 87

theorem table_bnd (a : Bank) : 80 ≤ (table a).val ∧ (table a).val ≤ 83 := by
  rcases a with ⟨i,j⟩;cases i <;> cases j <;> decide

theorem stream_bnd (a : Bank) : 84 ≤ (stream a).val ∧ (stream a).val ≤ 87 := by
  rcases a with ⟨i,j⟩;cases i <;> cases j <;> decide

def Safe (j : Reg) :=
  j.val < 63 ∨ 76 < j.val ∧ j.val < 100 ∨ 124 < j.val ∧ j.val < 220 ∨ 223 < j.val
def Stable (s t : State b) := ∀ j, Safe j → t.reg j = s.reg j

theorem Stable.of_local (h : Desc.Stable s t) : Stable s t :=
  fun j hj => h j (by unfold Safe at hj;unfold Desc.Safe;omega)

theorem Stable.trans (h : Stable s t) (k : Stable t z) : Stable s z :=
  fun j hj => (k j hj).trans (h j hj)

theorem clock_kept (h : Clock s r n) (fr : Stable s t) : Clock t r n :=
  ⟨(congrArg Fin.val (fr 88 (by unfold Safe;decide))).trans h.trigger,
    (congrArg Fin.val (fr 135 (by unfold Safe;decide))).trans h.width,h.big⟩

theorem keeps (st : g.Still s t) (fr : Stable s t) (a : Bank) : Select.Keeps g a s t :=
  ⟨fun x hx => st _ (.inr (.inl ((Nat.le_add_right _ _).trans ((g.work_lower _).trans hx.1)))),
    fr _ (by have := Select.end_bounds a;unfold Safe;omega)⟩

def initial (a : Bank) : List Op := [.mov 63 (stream a),.alu .sub 64 (Select.endReg a) 63]
def step (a : Bank) : List Op := [
  .load 67 63,.lit 65 10,.alu .mul 67 67 65,.alu .add 67 67 (table a),
  .lit 65 1,.alu .add 63 63 65,.alu .sub 64 64 65]
def consume (a : Bank) := Cmd.loop 64 (.seq (block (step a)) (Desc.code a))
def program (a : Bank) := Cmd.seq (block (initial a)) (consume a)

theorem start_stable (s : State b) (a : Bank) : Stable s (execute (initial a) s) := by
  intro j hj
  have ne (u : Reg) (hu : ¬ Safe u) : j ≠ u := by rintro rfl;exact hu hj
  apply saved (block_exec _ _)
  simp [saves,silent,block,initial,ne 63 (by unfold Safe;decide),ne 64 (by unfold Safe;decide)]

theorem step_stable (s : State b) (a : Bank) : Stable s (execute (step a) s) := by
  intro j hj
  have ne (u : Reg) (hu : ¬ Safe u) : j ≠ u := by rintro rfl;exact hu hj
  apply saved (block_exec _ _)
  simp [saves,silent,block,step,ne 63 (by unfold Safe;decide),ne 64 (by unfold Safe;decide),
    ne 65 (by unfold Safe;decide),ne 67 (by unfold Safe;decide)]

structure Cursor (s : State b) (p n : ℕ) : Prop where
  atSlot : (s.reg 63).val = p
  left : (s.reg 64).val = n
  room : p+n < 2^b

theorem Cursor.opened (a : Bank) (first : (s.reg (stream a)).val = p)
    (last : (s.reg (Select.endReg a)).val = p+n) :
    Cursor (execute (initial a) s) p n := by
  have sp : p+n < 2^b := last ▸ (s.reg (Select.endReg a)).isLt
  refine ⟨first,?_,sp⟩
  have he : (execute (initial a) s).reg 64 =
      Bin.eval .sub (s.reg (Select.endReg a)) (s.reg (stream a)) := by
    rcases a with ⟨i,j⟩;cases i <;> cases j <;> rfl
  rw [he,Bin.eval,last,first,word_val,show p+n+2^b-p = n+2^b by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def addr (s : State b) (a : Bank) (j : ℕ) := (s.reg (table a)).val + 10*j

theorem Cursor.next (h : Cursor s p (n+1)) (a : Bank) :
    Cursor (execute (step a) s) (p+1) n := by
  have hs := h.room
  have hw : 1 < 2^b := by omega
  refine ⟨?_,?_,by omega⟩
  · change (Bin.eval .add (s.reg 63) (word b 1)).val = _
    rw [Bin.eval,h.atSlot,word_exact hw,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 64) (word b 1)).val = _
    rw [Bin.eval,h.left,word_exact hw,show n+1+2^b-1=n+2^b by omega,
      word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem Cursor.keep (h : Cursor s p n) (fr : Desc.Stable s t) : Cursor t p n :=
  ⟨(congrArg Fin.val (fr 63 (by unfold Desc.Safe;decide))).trans h.atSlot,
    (congrArg Fin.val (fr 64 (by unfold Desc.Safe;decide))).trans h.left,h.room⟩

theorem Cursor.points (h : Cursor s p n) (hw : s.mem (word b p) = word b j)
    (low : addr s a j + 10 ≤ g.space.base) :
    ((execute (step a) s).reg 67).val = addr s a j := by
  have hs : g.space.base < 2^b := (Nat.le_add_right _ _).trans_lt g.space.capacity
  have he : (execute (step a) s).reg 67 =
      Bin.eval .add (Bin.eval .mul (s.mem (s.reg 63)) (word b 10)) (s.reg (table a)) := by
    rcases a with ⟨i,j⟩;cases i <;> cases j <;> rfl
  have hp : s.reg 63 = word b p := by rw [←h.atSlot,word_round]
  unfold addr at *
  rw [he,Bin.eval,Bin.eval,hp,hw,word_exact (by omega : j < 2^b),
    word_exact (by omega : 10 < 2^b),Nat.mul_comm j 10,word_exact (by omega : 10*j < 2^b),
    word_exact (by omega : 10*j+(s.reg (table a)).val < 2^b)]
  omega

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r}

structure Deck (g : Book E K r b) (q : c.At) (X Y : Labels E r) (s : State b) : Prop where
  output : ∀ a, (s.reg (stream a)).val = g.output a
  low : ∀ a j, j < (g.group a).length → addr s a j+10 ≤ g.space.base
  cards : ∀ a j v, (g.group a)[j]? = some v → Card g q X Y s (addr s a j) a v

theorem Deck.keep (deck : Deck g q X Y s) (fr : Stable s t) (st : g.Still s t) :
    Deck g q X Y t := by
  have eq (a : Bank) (j : ℕ) : addr t a j = addr s a j := by
    rw [addr,addr,fr _ (by have := table_bnd a;unfold Safe;omega)]
  refine ⟨fun a => ?_,fun a j hj => ?_,?_⟩
  · rw [fr _ (by have := stream_bnd a;unfold Safe;omega),deck.output]
  · rw [eq];exact deck.low a j hj
  · intro a j v hv
    have hj : j < (g.group a).length := by
      by_contra! hn;rw [List.getElem?_eq_none hn] at hv;contradiction
    rw [eq]
    exact (deck.cards a j v hv).keep st (deck.low a j hj)

end WMI.GX.Net.Physical.Book.Dispatch
