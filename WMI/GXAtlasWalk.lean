import WMI.GXDictInit

/-!
# Division-free packet cursor for static table construction

Consecutive slots walk one forward label and one lane at a time.
At the end of a word the pointer advances by the number of bit
planes. The physical width need not be a power of two.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM Rank

variable {b f m i n w : ℕ} {s t : State b}

def loc (base width b j : ℕ) := base + (j/b)*width

structure Cursor (s : State b) (f n m w i : ℕ) : Prop where
  one : s.reg 13 = word b 1
  zero : s.reg 14 = word b 0
  ptr : s.reg 30 = word b f
  rest : s.reg 31 = word b n
  base : s.reg 36 = word b (loc m w b i)
  digit : s.reg 37 = word b (i%b)
  lanes : s.reg 38 = word b b
  width : s.reg 39 = word b w

def bump : List Op := [.alu .add 30 30 13,.alu .sub 31 31 13,
  .alu .add 37 37 13,.alu .eq 44 37 38]
def wrap : List Op := [.mov 37 14,.alu .add 36 36 39]
def tick := Cmd.seq (block bump) (.branch 44 (block wrap) .skip)

theorem nextLoc (h : 0 < b) (i m w : ℕ) :
    if i%b+1=b then loc m w b (i+1) = loc m w b i + w ∧ (i+1)%b = 0
    else loc m w b (i+1) = loc m w b i ∧ (i+1)%b = i%b+1 := by
  have e : i+1 = i%b+1 + b*(i/b) := by have := Nat.mod_add_div i b;omega
  unfold loc
  rw [e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ h]
  split
  · rename_i he
    rw [he,Nat.div_self h,Nat.mod_self,Nat.add_comm 1,Nat.succ_mul,Nat.add_assoc]
    exact ⟨rfl,rfl⟩
  · have hl : i%b+1 < b := by have := Nat.mod_lt i h;omega
    rw [Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl,Nat.zero_add]
    exact ⟨rfl,rfl⟩

theorem move (h : Cursor s f (n+1) m w i) (hb : 0 < b) (hn : n+1 < 2^b) :
    ∃ t k, Exec tick s k t ∧ k ≤ 8 ∧ Cursor t (f+1) n m w (i+1) ∧ t.mem = s.mem := by
  let v := execute bump s
  have ptr : v.reg 30 = word b (f+1) := by
    change Bin.eval .add (s.reg 30) (s.reg 13) = _
    rw [h.ptr,h.one,addWord]
  have rest : v.reg 31 = word b n := by
    change Bin.eval .sub (s.reg 31) (s.reg 13) = _
    rw [h.rest,h.one,dec hn]
  have num : v.reg 37 = word b (i%b+1) := by
    change Bin.eval .add (s.reg 37) (s.reg 13) = _
    rw [h.digit,h.one,addWord]
  have test : v.reg 44 = word b (if i%b+1=b then 1 else 0) := by
    change Bin.eval .eq (v.reg 37) (s.reg 38) = _
    have small := (Nat.mod_lt i hb).trans_le (le_refl b)
    rw [num,h.lanes,Bin.eval,word_exact ((show i%b+1 ≤ b from small).trans_lt
      Nat.lt_two_pow_self),word_exact Nat.lt_two_pow_self]
  have next := nextLoc hb i m w
  by_cases he : i%b+1=b
  · rw [ite_eq_left he] at test next
    have ne : v.reg 44 ≠ word b 0 := by rw [test];exact nonzero (by omega) (by decide)
    refine ⟨_,_,.seq (block_exec _ _) (.yes ne (block_exec _ _)),by decide,
      ⟨h.one,h.zero,ptr,rest,?_,by rw [next.2];exact h.zero,h.lanes,h.width⟩,rfl⟩
    change Bin.eval .add (s.reg 36) (s.reg 39) = _
    rw [h.base,h.width,addWord,next.1]
  · rw [ite_eq_right he] at test next
    exact ⟨_,_,.seq (block_exec _ _) (.no test .skip),by decide,
      ⟨h.one,h.zero,ptr,rest,by rw [next.1];exact h.base,
        by rw [next.2];exact num,h.lanes,h.width⟩,rfl⟩

end WMI.GX.Net.Physical.Book.Link.Build.Atlas
