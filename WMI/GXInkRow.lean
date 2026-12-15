import WMI.GXInkIssue

/-!
# Target-side endpoint visit, including bit-plane materialization

The operation compares one tag, reads its actual price, performs
one exact logarithmic lookup, writes price and eligibility, and
advances both cursors. All outside data and future lane bits survive.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Ink
open WMI.RAM Lane Lane.Stream Rank

variable {b p m N i d a n f r k j c : ℕ} {side mask : Bool}
variable {s t : State b} {z : Fin r → ℤ} {xs : List ℕ} {x : ℤ}

def action (side mask : Bool) := Cmd.seq (issue side mask) writePair
def row (side mask : Bool) := Cmd.seq (action side mask) Atlas.tick

def transient (j : Reg) := decide (j.val=12 ∨ 15 ≤ j.val ∧ j.val ≤ 21 ∨
    26 ≤ j.val ∧ j.val ≤ 29 ∨ j.val=34 ∨ j.val=43 ∨ 110 ≤ j.val ∧ j.val ≤ 121)
def clobber (j : Reg) :=
  transient j || decide (j.val=30 ∨ j.val=31 ∨ j.val=36 ∨ j.val=37 ∨ j.val=44)
theorem issue_checked (side mask : Bool) : check transient (issue side mask) = true := by
  cases side <;> cases mask <;> decide
theorem action_checked (side mask : Bool) : check transient (action side mask) = true := by
  rw [action,check,issue_checked,Bool.true_and];decide
theorem row_checked (side mask : Bool) : check clobber (row side mask) = true := by
  cases side <;> cases mask <;> decide

structure Tools (s : State b) (d r k a n p m : ℕ) (side : Bool) : Prop
    extends Open s d r k, Reader s a side where
  ordinary : s.reg 40 = word b n
  displacement : s.reg 54 = word b (m-p)

theorem Tools.keep (h : Tools s d r k a n p m side) {l : ℕ} (e : Exec (row side mask) s l t) :
    Tools t d r k a n p m side := by
  have fr := frame e (row_checked _ _)
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals rw [fr _ (by decide)]
  all_goals first | exact h.one | exact h.zero | exact h.high | exact h.shift | exact h.mask |
    exact h.radixWord | exact h.base | exact h.size | exact h.priceBase | exact h.stride |
    exact h.ordinary | exact h.displacement

theorem draw (h : Tools s d r xs.length a n p m side)
    (H : Room b p m N (planes r)) (cur : Atlas.Cursor s f c m (planes r) i)
    (label : s.mem (word b f) = word b j) (input : atPrice s a j side x)
    (hn : n < 2^b) (hj : j < 2^b) (mask : Bool) (hi : i<N)
    (bound : ∀ i, Clean b r (z i)) (fit : Clean b r x)
    (exactKeys : Exact b z xs) (words : Words s d xs) :
    ∃ t k, Exec (action side mask) s k t ∧ k ≤ queryFee r + 14*planes r + 31 ∧
      H.Step s t i (serial z (price mask n j x)) (active mask n j) ∧
      Atlas.Cursor t f c m (planes r) i := by
  have src : Source s d r xs.length f a n side :=
    ⟨h.toOpen,h.priceBase,h.stride,cur.ptr,h.ordinary⟩
  obtain ⟨u,l,e,hl,mem,flag,v⟩ := issue_exec src label input hn hj mask bound fit exactKeys words
  have fr := frame e (issue_checked _ _)
  have prepared : Input u (Atlas.loc p (planes r) b i) (Atlas.loc m (planes r) b i)
      (planes r) (lane H.positive i) (serial z (price mask n j x)) (active mask n j) := by
    refine ⟨v,(fr 36 (by decide)).trans cur.base,(fr 37 (by decide)).trans cur.digit,
      (fr 39 (by decide)).trans cur.width,flag,?_⟩
    rw [fr 54 (by decide),h.displacement,Atlas.loc,Atlas.loc,Nat.add_sub_add_right]
  have boundWord := (serial_small z (price mask n j x)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) H.wide)
  obtain ⟨t,et,res⟩ := paint prepared (H.fits hi).1 (H.fits hi).2 boundWord H.big
  have full : Exec (action side mask) s (l+(14*planes r+24)) t := .seq e et
  have stable := frame full (action_checked _ _)
  refine ⟨_,_,full,by omega,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rcases res with ⟨pr,ma,away⟩
    unfold Bits.Index.Points at pr ma
    rw [mem] at pr ma
    exact ⟨pr,ma,fun q hp hm => (away _ hp hm).trans (congrFun mem _)⟩
  all_goals rw [stable _ (by decide)]
  all_goals first | exact cur.one | exact cur.zero | exact cur.ptr | exact cur.rest |
    exact cur.base | exact cur.digit | exact cur.lanes | exact cur.width

theorem one (h : Tools s d r xs.length a n p m side)
    (H : Room b p m N (planes r)) (cur : Atlas.Cursor s f (c+1) m (planes r) i)
    (label : s.mem (word b f) = word b j) (input : atPrice s a j side x)
    (hn : n < 2^b) (hj : j < 2^b) (mask : Bool) (hi : i<N) (hc : c+1 < 2^b)
    (bound : ∀ i, Clean b r (z i)) (fit : Clean b r x)
    (exactKeys : Exact b z xs) (words : Words s d xs) :
    ∃ t k, Exec (row side mask) s k t ∧ k ≤ queryFee r + 14*planes r + 39 ∧
      H.Step s t i (serial z (price mask n j x)) (active mask n j) ∧
      Atlas.Cursor t (f+1) c m (planes r) (i+1) ∧ Tools t d r xs.length a n p m side := by
  obtain ⟨u,l,e,hl,step,ready⟩ := draw h H cur label input hn hj mask hi bound fit exactKeys words
  obtain ⟨t,k,et,hk,done,mem⟩ := Atlas.move ready H.positive hc
  have run : Exec (row side mask) s (l+k) t := .seq e et
  refine ⟨_,_,run,by omega,?_,done,h.keep run⟩
  rcases step with ⟨pr,ma,away⟩
  unfold Bits.Index.Points at pr ma
  rw [←mem] at pr ma
  exact ⟨pr,ma,fun q hp hm => (congrFun mem _).trans (away _ hp hm)⟩

end WMI.GX.Net.Physical.Book.Link.Build.Ink
