import WMI.GXInkRow

/-!
# Complete target price and eligibility arrays from current prices

The length-N forward table is visited exactly once. The lookup table
does not move. A single proof covers ordinary labels, singleton basics
and free shadows. No matrix visitation is included in this operation.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Ink
open WMI.RAM Lane Lane.Stream Rank

variable {b p m N i d a n f r k j c : ℕ} {side mask : Bool}
variable {s t : State b} {z : Fin r → ℤ} {xs : List ℕ}
variable {tag : ℕ → ℕ} {val : ℕ → ℤ}

structure Tape (s : State b) (p f a N r : ℕ) (side : Bool)
    (tag : ℕ → ℕ) (val : ℕ → ℤ) : Prop where
  low : f+N ≤ p
  price : ∀ i < N, a+8*tag i+8 ≤ p
  read : ∀ i < N, s.mem (word b (f+i)) = word b (tag i)
  cell : ∀ i < N, atPrice s a (tag i) side (val i)
  fit : ∀ i < N, Clean b r (val i)

theorem Tape.keep (h : Tape s p f a N r side tag val) (cap : p < 2^b)
    (fr : ∀ x, x.val < p → t.mem x = s.mem x) :
    Tape t p f a N r side tag val := by
  refine ⟨h.low,h.price,?_,?_,h.fit⟩
  · intro i hi
    have := h.low
    rw [fr _ (by rw [word_exact (by omega)];omega),h.read i hi]
  · intro i hi
    have := h.price i hi
    have : side.toNat ≤ 1 := by cases side <;> decide
    unfold atPrice
    rw [fr _ (by rw [word_exact (by omega)];omega)]
    exact h.cell _ hi

def loop (side mask : Bool) := Cmd.loop 31 (row side mask)
def total (r N : ℕ) := (queryFee r+14*planes r+41)*N+1

theorem paintAll (h : Tools s d r xs.length a n p m side)
    (H : Room b p m N (planes r)) (cur : Atlas.Cursor s (f+i) c m (planes r) i)
    (src : Tape s p f a N r side tag val)
    (hn : n < 2^b) (hi : i+c = N) (mask : Bool)
    (bound : ∀ i, Clean b r (z i))
    (exactKeys : Exact b z xs) (words : Words s d xs) (data : d+xs.length ≤ p) :
    ∃ t k, Exec (loop side mask) s k t ∧ k ≤ total r c ∧
      Away s t p m N (planes r) ∧
      (∀ j, i ≤ j → j < N → H.Live t j (serial z (price mask n (tag j) (val j)))
        (active mask n (tag j))) ∧
      ∀ j < i, ∀ y flag, H.Live s j y flag → H.Live t j y flag := by
  induction c generalizing i s with
  | zero =>
    exact ⟨s,1,.stop cur.rest,by simp [total],fun _ _ _ => rfl,by intro j hj hk;omega,
      fun _ _ _ _ h => h⟩
  | succ c ih =>
    have cap : p < 2^b := by have := H.split;have := H.high;omega
    have lt : i < N := by omega
    have hj := src.price i lt
    have lim : c+1 < 2^b := by have := src.low;omega
    obtain ⟨u,k,e,hk,step,next,stage⟩ :=
      one h H cur (src.read i lt) (src.cell i lt) hn (by omega) mask lt lim
        bound (src.fit i lt) exactKeys words
    have fw := step.away lt
    have old : Words u d xs := words.keep (by omega) (fun x _ hx => fw.low H _ (hx.trans_le data))
    rw [Nat.add_assoc f] at next
    obtain ⟨t,l,et,hl,ft,painted,kept⟩ :=
      ih stage next (src.keep cap (fw.low H)) (by omega) old
    have pos : s.reg 31 ≠ word b 0 := by
      rw [cur.rest];exact nonzero lim (Nat.succ_pos _)
    refine ⟨_,_,.more pos e et,?_,fw.trans ft,?_,?_⟩
    · unfold total at hl ⊢
      rw [Nat.mul_add,Nat.mul_one];omega
    · intro j hj hi
      rcases eq_or_lt_of_le hj with eq|ne
      · subst j
        exact kept i (by omega) _ _ (step.hit (serial_small _ _))
      · exact painted j ne hi
    · intro j hj y flag live
      exact kept j (by omega) _ _ (step.keep lt (by omega) (by omega) live)

theorem sweep (h : Tools s d r xs.length a n p m side)
    (H : Room b p m N (planes r)) (cur : Atlas.Cursor s f N m (planes r) 0)
    (src : Tape s p f a N r side tag val)
    (hn : n < 2^b) (mask : Bool) (bound : ∀ i, Clean b r (z i))
    (exactKeys : Exact b z xs) (words : Words s d xs) (data : d+xs.length ≤ p) :
    ∃ t k, Exec (loop side mask) s k t ∧ k ≤ total r N ∧
      Away s t p m N (planes r) ∧
      (∀ j < N, H.Live t j (serial z (price mask n (tag j) (val j)))
        (active mask n (tag j))) ∧
      (∀ j, clobber j = false → t.reg j = s.reg j) := by
  obtain ⟨t,k,e,hk,fr,live,_⟩ := paintAll h H (f:=f) (i:=0) cur src hn (Nat.zero_add _) mask
    bound exactKeys words data
  exact ⟨_,_,e,hk,fr,fun j hj => live j (Nat.zero_le _) hj,frame e (row_checked side mask)⟩

end WMI.GX.Net.Physical.Book.Link.Build.Ink
