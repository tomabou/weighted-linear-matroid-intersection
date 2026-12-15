import WMI.GXAtlasPut

/-!
# Scattering an endpoint coordinate by its permanent tag

The forward slot map is sequential. The destination is the tag's
physical endpoint record. A singleton is marked only if the slot
belongs to the basis. Free shadows never become starts or terminals.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM Rank

variable {b f c m w i n p j : ℕ} {s t : State b} {a : Bank}

def cell (p : ℕ) (side : Bool) (tag : ℕ) := p + 8*tag + 4*side.toNat
def flag (n : ℕ) (free : Bool) (j : ℕ) := if n ≤ j ∧ free = false then 1 else 0

structure Mark (s : State b) (p n m w : ℕ) (a : Bank) (i j : ℕ) : Prop where
  addr : s.mem (word b (cell p a.1 j)) = word b (loc m w b i)
  lane : s.mem (word b (cell p a.1 j+1)) = word b (i%b)
  left : s.mem (word b (cell p a.1 j+2)) = word b (if a.1 then 0 else flag n a.2 j)
  right : s.mem (word b (cell p a.1 j+3)) = word b (if a.1 then flag n a.2 j else 0)

structure Head (s : State b) (p n : ℕ) (a : Bank) : Prop where
  stride : s.reg 33 = word b 8
  start : s.reg 35 = word b (p + 4*a.1.toNat)
  labels : s.reg 40 = word b n
  basic : s.reg 41 = word b (!a.2).toNat

def get : List Op := [.load 34 30,.alu .mul 42 34 33,.alu .add 42 42 35,
   .alu .lt 43 34 40,.alu .sub 43 13 43,.alu .mul 43 43 41]
def values (side : Bool) : List Reg := [36,37,if side then 14 else 43,if side then 43 else 14]
def scatter (side : Bool) := get ++ flush (values side)
def update (side : Bool) := Cmd.seq (block (scatter side)) tick

theorem get_ok (hd : Head s p n a) (h : Cursor s f c m w i)
    (label : s.mem (word b f) = word b j)
    (hn : n < 2^b) (hj : j < 2^b) (big : 1 < 2^b) :
    (execute get s).reg 42 = word b (cell p a.1 j) ∧
      (execute get s).reg 43 = word b (flag n a.2 j) := by
  have val : (execute get s).reg 34 = word b j := by
    change s.mem (s.reg 30) = _
    rw [h.ptr,label]
  constructor
  · change Bin.eval .add (Bin.eval .mul ((execute get s).reg 34) (s.reg 33)) (s.reg 35) = _
    rw [val,hd.stride,hd.start,timesWord,addWord,cell,show j*8+(p+4*a.1.toNat)=p+8*j+4*a.1.toNat by omega]
  · change Bin.eval .mul (Bin.eval .sub (s.reg 13) (Bin.eval .lt
      ((execute get s).reg 34) (s.reg 40))) (s.reg 41) = _
    rw [h.one,val,hd.labels,hd.basic,show Bin.eval .lt (word b j) (word b n) =
      word b (if j<n then 1 else 0) by rw [Bin.eval,word_exact hj,word_exact hn],
      WMI.Search.Parser.sub (by split <;> decide) big,timesWord]
    cases e : a.2 <;> by_cases he : j<n <;> simp [flag,he,show n ≤ j ↔ ¬ j<n from not_lt.symm]

theorem row (hd : Head s p n a) (h : Cursor s f c m w i)
    (label : s.mem (word b f) = word b j)
    (hn : n < 2^b) (hj : j < 2^b) (room : cell p a.1 j+4 < 2^b) :
    let t := execute (scatter a.1) s
    Mark t p n m w a i j ∧ Frame s t (cell p a.1 j) 4 ∧ Cursor t f c m w i := by
  intro t
  obtain ⟨ptr,test⟩ := get_ok hd h label hn hj (by omega)
  have writes : Written (execute get s) t (cell p a.1 j) (values a.1) := by
    unfold t scatter
    rw [execute_append]
    exact flush_ok ptr h.one (by cases a.1 <;> decide) room
  have stable (l : Reg) (hl : l.val = 13 ∨ l.val = 14 ∨ l.val = 30 ∨ l.val = 31 ∨
      36 ≤ l.val ∧ l.val ≤ 39) : t.reg l = s.reg l := by
    apply frame (block_exec _ _) (f:=fun u => decide (u.val=34 ∨ u.val=42 ∨ u.val=43))
    · cases a.1 <;> decide
    · simp only [decide_eq_false_iff_not];omega
  refine ⟨⟨writes.field 0 36 rfl |>.trans h.base,writes.field 1 37 rfl |>.trans h.digit,?_,?_⟩,
    fun z hz => writes.frame z hz,
    ⟨(stable 13 (by decide)).trans h.one,(stable 14 (by decide)).trans h.zero,
      (stable 30 (by decide)).trans h.ptr,(stable 31 (by decide)).trans h.rest,
      (stable 36 (by decide)).trans h.base,(stable 37 (by decide)).trans h.digit,
      (stable 38 (by decide)).trans h.lanes,(stable 39 (by decide)).trans h.width⟩⟩
  · rw [writes.field 2 (if a.1 then 14 else 43) rfl]
    split <;> first | exact test | exact h.zero
  · rw [writes.field 3 (if a.1 then 43 else 14) rfl]
    split <;> first | exact test | exact h.zero

theorem applyRow (hd : Head s p n a) (h : Cursor s f (c+1) m w i)
    (label : s.mem (word b f) = word b j)
    (hn : n < 2^b) (hj : j < 2^b) (room : cell p a.1 j+4 < 2^b) (hc : c+1 < 2^b) :
    ∃ t k, Exec (update a.1) s k t ∧ k ≤ 22 ∧ Mark t p n m w a i j ∧
      Frame s t (cell p a.1 j) 4 ∧ Cursor t (f+1) c m w (i+1) ∧ Head t p n a := by
  obtain ⟨written,fr,cur⟩ := row hd h label hn hj room
  have hb : 0 < b := by by_contra! hz;rw [Nat.eq_zero_of_le_zero hz,pow_zero] at room;omega
  obtain ⟨t,k,e,hk,out,mem⟩ := move cur hb hc
  have ex : Exec (update a.1) s ((scatter a.1).length+k) t := .seq (block_exec _ _) e
  have stable (l : Reg) (hl : l.val = 33 ∨ l.val = 35 ∨ l.val = 40 ∨ l.val = 41) :
      t.reg l = s.reg l := by
    apply frame ex (f:=fun u => decide (u.val=30 ∨ u.val=31 ∨ u.val=34 ∨ u.val=36 ∨
      u.val=37 ∨ u.val=42 ∨ u.val=43 ∨ u.val=44))
    · cases a.1 <;> decide
    · simp only [decide_eq_false_iff_not];omega
  refine ⟨_,_,ex,?_,?_,fun z hz => (congrFun mem z).trans (fr z hz),out,
    ⟨(stable 33 (by decide)).trans hd.stride,(stable 35 (by decide)).trans hd.start,
      (stable 40 (by decide)).trans hd.labels,(stable 41 (by decide)).trans hd.basic⟩⟩
  · change 14+k ≤ 22;omega
  · refine ⟨?_,?_,?_,?_⟩ <;> rw [mem]
    · exact written.addr
    · exact written.lane
    · exact written.left
    · exact written.right

end WMI.GX.Net.Physical.Book.Link.Build.Atlas
