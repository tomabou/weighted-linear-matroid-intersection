import WMI.GXExchange

/-!
# Flat ten-word activation descriptors

Every source has exactly ten words. Field 0 is an active flag; the
remaining fields are raw pointers, strides, and scalar values. Loading
does not depend on the field, matrix dimensions, or number of waves.
-/
namespace WMI.GX.Net.Physical.Book.Desc
open WMI.RAM WMI.Packed.Rows WMI.GX.Bits Lane Lane.Stream

variable {E K : Type} {r b p n v : ℕ} {g : Book E K r b} {s t z : State b}
variable {a : Bank} {u : Exchange.Pointers}

def field (s : State b) (p j : ℕ) := s.mem (word b (p+j))
def same (s t : State b) (p : ℕ) :=
  ∀ j < 10, field t p j = field s p j

theorem frozen (st : g.Still s t) (low : p+10 ≤ g.space.base) : same s t p := by
  intro j hj
  have hs : g.space.base < 2^b := (Nat.le_add_right _ _).trans_lt g.space.capacity
  exact st _ (.inl (by rw [word_exact (by omega)];omega))

def Safe (j : Reg) :=
  j.val < 66 ∨ 76 < j.val ∧ j.val < 100 ∨ 124 < j.val ∧ j.val < 220 ∨ 223 < j.val
def Stable (s t : State b) := ∀ j, Safe j → t.reg j = s.reg j

theorem Stable.trans (h : Stable s t) (k : Stable t z) : Stable s z :=
  fun j hj => (k j hj).trans (h j hj)

theorem Stable.of_pres (h : Preserved s t) : Stable s t :=
  fun j hj => h j (by unfold Safe at hj;omega)

def fetch : List Op := [
  .lit 124 0,.alu .add 124 67 124,.load 66 124,
  .lit 124 1,.alu .add 124 67 124,.load 68 124,
  .lit 124 2,.alu .add 124 67 124,.load 69 124,
  .lit 124 3,.alu .add 124 67 124,.load 70 124,
  .lit 124 4,.alu .add 124 67 124,.load 71 124,
  .lit 124 5,.alu .add 124 67 124,.load 72 124,
  .lit 124 6,.alu .add 124 67 124,.load 73 124,
  .lit 124 7,.alu .add 124 67 124,.load 74 124,
  .lit 124 8,.alu .add 124 67 124,.load 75 124,
  .lit 124 9,.alu .add 124 67 124,.load 76 124]

structure Loaded (s t : State b) (p : ℕ) : Prop where
  memory : t.mem = s.mem
  stable : Stable s t
  c66 : t.reg 66 = field s p 0
  c68 : t.reg 68 = field s p 1
  c69 : t.reg 69 = field s p 2
  c70 : t.reg 70 = field s p 3
  c71 : t.reg 71 = field s p 4
  c72 : t.reg 72 = field s p 5
  c73 : t.reg 73 = field s p 6
  c74 : t.reg 74 = field s p 7
  c75 : t.reg 75 = field s p 8
  c76 : t.reg 76 = field s p 9

theorem load (h : (s.reg 67).val = p) : Loaded s (execute fetch s) p := by
  have cell (j : ℕ) : s.mem (Bin.eval .add (s.reg 67) (word b j)) = field s p j := by
    rw [Bin.eval,h,word_val,field]
    congr 1
    exact Fin.ext (Nat.add_mod_mod p j _)
  refine ⟨rfl,?_,cell 0,cell 1,cell 2,cell 3,cell 4,cell 5,cell 6,cell 7,cell 8,cell 9⟩
  intro j hj
  have ne (u : Reg) (hu : ¬ Safe u) : j ≠ u := by rintro rfl;exact hu hj
  apply saved (block_exec _ _)
  simp [saves,silent,block,fetch,ne 66 (by unfold Safe;decide),
    ne 68 (by unfold Safe;decide),
    ne 69 (by unfold Safe;decide),
    ne 70 (by unfold Safe;decide),
    ne 71 (by unfold Safe;decide),
    ne 72 (by unfold Safe;decide),
    ne 73 (by unfold Safe;decide),
    ne 74 (by unfold Safe;decide),
    ne 75 (by unfold Safe;decide),
    ne 76 (by unfold Safe;decide),
    ne 124 (by unfold Safe;decide)]

structure Clock (s : State b) (r n : ℕ) : Prop where
  trigger : (s.reg 88).val = n
  width : (s.reg 135).val = planes r
  big : 1 < b

theorem Clock.keep (h : Clock s r n) (st : Stable s t) : Clock t r n :=
  ⟨(congrArg Fin.val (st 88 (by unfold Safe;decide))).trans h.trigger,
    (congrArg Fin.val (st 135 (by unfold Safe;decide))).trans h.width,h.big⟩

structure PackedFields (g : Book E K r b) (a : Bank) (s : State b) (p : ℕ)
    (u : Exchange.Pointers) (v : ℕ) : Prop where
  source : (field s p 1).val = (g.space.plan a).atP 0 (fixed a)
  trigger : (field s p 2).val = (g.space.plan a).atP 0 101
  serial : (field s p 3).val = v
  base : (field s p 4).val = g.space.lo a
  count : (field s p 5).val = packets (extent g.labels.length r a) b
  zero : (field s p 6).val = u.zero
  avail : (field s p 7).val = u.avail
  jump : (field s p 8).val = u.jump
  step : (field s p 9).val = u.step
  first : u.zero + packets (extent g.labels.length r a) b * u.jump < g.space.lo a
  second : u.avail + packets (extent g.labels.length r a) b * u.step < g.space.lo a

theorem PackedFields.keep (h : PackedFields g a s p u v) (he : same s t p) :
    PackedFields g a t p u v := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,h.first,h.second⟩
  · rw [he _ (by decide),h.source]
  · rw [he _ (by decide),h.trigger]
  · rw [he _ (by decide),h.serial]
  · rw [he _ (by decide),h.base]
  · rw [he _ (by decide),h.count]
  · rw [he _ (by decide),h.zero]
  · rw [he _ (by decide),h.avail]
  · rw [he _ (by decide),h.jump]
  · rw [he _ (by decide),h.step]

theorem PackedFields.opened (h : PackedFields g a s p u v) (l : Loaded s t p)
    (clock : Clock s r n) : Exchange.Ports g a t u v n := by
  have hc := clock.keep l.stable
  refine ⟨⟨?_,?_,?_,hc.trigger,hc.width,hc.big⟩,?_,?_,?_,?_,?_,?_,h.first,h.second⟩
  · rw [l.c68,h.source]
  · rw [l.c69,h.trigger]
  · rw [l.c70,h.serial]
  · rw [l.c71,h.base]
  · rw [l.c72,h.count]
  · rw [l.c73,h.zero]
  · rw [l.c74,h.avail]
  · rw [l.c75,h.jump]
  · rw [l.c76,h.step]

def mateSetup : List Op := [.mov 100 68,.mov 101 69,.mov 102 88,.mov 106 135,
  .mov 220 70,.mov 221 71,.mov 222 72,.mov 223 73]
def mate := Cmd.seq (block mateSetup) Bits.Mate.program

theorem mateStable (s : State b) : Stable s (execute mateSetup s) := by
  intro j hj
  have ne (u : Reg) (hu : ¬ Safe u) : j ≠ u := by rintro rfl;exact hu hj
  apply saved (block_exec _ _)
  simp [saves,silent,block,mateSetup,ne 100 (by unfold Safe;decide),
    ne 101 (by unfold Safe;decide),
    ne 102 (by unfold Safe;decide),
    ne 106 (by unfold Safe;decide),
    ne 220 (by unfold Safe;decide),
    ne 221 (by unfold Safe;decide),
    ne 222 (by unfold Safe;decide),
    ne 223 (by unfold Safe;decide)]

variable {x y wt : ℤ} {m : Bool} {addr : ℕ} {i : Fin b}

structure MateFields (s : State b) (p addr : ℕ) (i : Fin b) (x y wt : ℤ) (m : Bool) : Prop where
  address : (field s p 1).val = addr
  index : (field s p 2).val = i.val
  weight : field s p 3 = Signed.enc b wt
  left : field s p 4 = Signed.enc b x
  right : field s p 5 = Signed.enc b (-y)
  matched : field s p 6 = word b m.toNat

theorem MateFields.keep (h : MateFields s p addr i x y wt m) (he : same s t p) :
    MateFields t p addr i x y wt m := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [he _ (by decide),h.address]
  · rw [he _ (by decide),h.index]
  · rw [he _ (by decide),h.weight]
  · rw [he _ (by decide),h.left]
  · rw [he _ (by decide),h.right]
  · rw [he _ (by decide),h.matched]

theorem MateFields.opened (h : MateFields s p addr i x y wt m) (l : Loaded s t p)
    (clock : Clock s r n) (fit : addr+planes r < 2^b) :
    Bits.Mate.Ports (execute mateSetup t) addr (planes r) i n x y wt m := by
  have hc := clock.keep l.stable
  exact ⟨(congrArg Fin.val l.c68).trans h.address,(congrArg Fin.val l.c69).trans h.index,
    show t.reg 88 = word b n by rw [←hc.trigger,word_round],hc.width,l.c70.trans h.weight,
    l.c71.trans h.left,l.c72.trans h.right,l.c73.trans h.matched,fit,hc.big⟩

end WMI.GX.Net.Physical.Book.Desc
