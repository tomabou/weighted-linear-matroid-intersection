import WMI.GXAtlasLoop
import WMI.GXWriteLane

/-!
# Twin scatter of a price and an eligibility bit

The availability mask is below the moving price array and uses
the same packet stride. Hence a fixed displacement gives its address
without a second division, even for non-dyadic physical widths.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Ink
open WMI.RAM Rank WMI.GX.Bits.Index

variable {b p m w x : ℕ} {s t u : State b} {i j : Fin b} {on : Bool}

def header : List Op := [.mov 110 36,.mov 111 37,.mov 113 39,.mov 114 29]
def gate : List Op := [.alu .sub 110 36 54,.mov 111 37,.lit 113 1,.mov 114 43]
def writePair := Cmd.seq (block header) (.seq scatter (.seq (block gate) scatter))

structure Input (s : State b) (p m w : ℕ) (i : Fin b) (x : ℕ) (on : Bool) : Prop where
  code : s.reg 29 = word b x
  cursor : s.reg 36 = word b m
  digit : s.reg 37 = word b i.val
  width : s.reg 39 = word b w
  active : s.reg 43 = word b on.toNat
  displacement : s.reg 54 = word b (m-p)

structure Changed (s t : State b) (p m w : ℕ) (i : Fin b) (x : ℕ) (on : Bool) : Prop where
  price : Points s t m w i x
  mask : Points s t p 1 i on.toNat
  frame : ∀ z, (z.val < p ∨ p+1 ≤ z.val) → (z.val < m ∨ m+w ≤ z.val) → t.mem z = s.mem z

def Placed (s : State b) (p m w : ℕ) (i : Fin b) (x : ℕ) (on : Bool) :=
  Bits.Lane s m w i x ∧ Bits.bit (s.mem (word b p)) i = on

theorem Changed.put (h : Changed s t p m w i x on) (hx : x < 2^w) : Placed t p m w i x on := by
  refine ⟨h.price.hit hx,?_⟩
  have q := h.mask 0 (by decide) i
  rw [Nat.add_zero,ite_eq_left rfl] at q
  rw [q]
  cases on <;> rfl

theorem Changed.same (h : Changed s t p m w i x on) {y : ℕ} {flag : Bool}
    (ne : j ≠ i) (placed : Placed s p m w j y flag) : Placed t p m w j y flag := by
  refine ⟨h.price.keep ne placed.1,?_⟩
  have q := h.mask 0 (by decide) j
  rwa [Nat.add_zero,ite_eq_right ne,placed.2] at q

theorem paint (h : Input s p m w i x on) (base : p < m) (room : m+w < 2^b)
    (hx : x < 2^b) (hb : 1 < b) :
    ∃ t, Exec writePair s (14*w+24) t ∧ Changed s t p m w i x on := by
  have start : At (execute header s) m w i := by
    refine ⟨?_,?_,?_,room,hb⟩
    · change (s.reg 36).val = _
      rw [h.cursor,word_exact (by omega)]
    · change (s.reg 37).val = _
      rw [h.digit,word_exact (i.isLt.trans Nat.lt_two_pow_self)]
    · change (s.reg 39).val = _
      rw [h.width,word_exact (by omega)]
  have hi : ((execute header s).reg 114).val = x := by
    change (s.reg 29).val = _
    rw [h.code,word_exact hx]
  obtain ⟨u,e,fr,row⟩ := write start hi
  have go : At (execute gate u) p 1 i := by
    refine ⟨?_,?_,word_exact (hb.trans Nat.lt_two_pow_self),by omega,hb⟩
    · change (Bin.eval .sub (u.reg 36) (u.reg 54)).val = _
      rw [fr.reg 36 (by decide),fr.reg 54 (by decide)]
      change (Bin.eval .sub (s.reg 36) (s.reg 54)).val = _
      rw [h.cursor,h.displacement,WMI.Search.Parser.sub (by omega) (by omega),
        show m-(m-p)=p by omega,word_exact (by omega)]
    · change (u.reg 37).val = _
      rw [fr.reg 37 (by decide)]
      change (s.reg 37).val = _
      rw [h.digit,word_exact (i.isLt.trans Nat.lt_two_pow_self)]
  have lo : ((execute gate u).reg 114).val = on.toNat := by
    change (u.reg 43).val = _
    rw [fr.reg 43 (by decide)]
    change (s.reg 43).val = _
    have : on.toNat ≤ 1 := by cases on <;> decide
    rw [h.active,word_exact (this.trans_lt (hb.trans Nat.lt_two_pow_self))]
  obtain ⟨t,et,ft,bit⟩ := write go lo
  refine ⟨t,?_,⟨?_,?_,fun z hz hh => (ft.mem z hz).trans (fr.mem z hh)⟩⟩
  · rw [show 14*w+24=header.length+(14*w+1+(gate.length+(14*1+1))) by
      change 14*w+24=4+(14*w+1+(4+(14*1+1)));omega]
    exact .seq (block_exec _ _) (.seq e (.seq (block_exec _ _) et))
  · intro k hk j
    rw [ft.mem _ (by rw [word_exact (by omega : m+k < 2^b)];omega)]
    exact row k hk j
  · intro k hk j
    have eq : (execute gate u).mem (word b (p+k)) = s.mem (word b (p+k)) :=
      fr.mem _ (by rw [word_exact (by omega : p+k < 2^b)];omega)
    rw [bit k hk j,eq]

end WMI.GX.Net.Physical.Book.Link.Build.Ink
