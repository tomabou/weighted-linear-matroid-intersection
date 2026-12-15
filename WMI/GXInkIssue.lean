import WMI.GXInkRoom
import WMI.GXDictQuery

/-!
# Producing a priced endpoint from a forward-map slot

Only a left free singleton is observed with a zero placeholder price.
The same sign and quotient code is used for the source descriptors.
The active flag (43) and serial word (29) are results, not arguments.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Ink
open WMI.RAM Lane Rank WMI.Cost.Radix
variable {b a d r n j f k : ℕ} {s t : State b} {x : ℤ} {xs : List ℕ}
variable {mask side : Bool} {z : Fin r → ℤ}

def active (mask : Bool) (n j : ℕ) := if mask then decide (j<n) else true
def price (mask : Bool) (n j : ℕ) (x : ℤ) := if active mask n j then x else 0

def choose (mask : Bool) : List Op :=
  if mask then [.alu .lt 43 34 40,.alu .mul 28 28 43] else [.mov 43 13]
def load (side mask : Bool) := fetch side ++ choose mask
def issue (side mask : Bool) := Cmd.seq (block (load side mask)) query

structure Source (s : State b) (d r k f a n : ℕ) (side : Bool) : Prop
    extends Open s d r k, Reader s a side where
  ptr : s.reg 30 = word b f
  ordinary : s.reg 40 = word b n

theorem choose_ok (one : s.reg 13 = word b 1) (tag : s.reg 34 = word b j)
    (num : s.reg 40 = word b n) (hx : s.reg 28 = Signed.enc b x)
    (hn : n < 2^b) (hj : j < 2^b) (mask : Bool) :
    (execute (choose mask) s).reg 43 = word b (active mask n j).toNat ∧
    (execute (choose mask) s).reg 28 = Signed.enc b (price mask n j x) := by
  cases mask
  · exact ⟨one,hx⟩
  · have lt : (execute (choose true) s).reg 43 = word b (active true n j).toNat := by
      change Bin.eval .lt (s.reg 34) (s.reg 40) = _
      rw [tag,num,Bin.eval,word_exact hj,word_exact hn]
      by_cases h : j<n <;> simp [active,h]
    refine ⟨lt,?_⟩
    change Bin.eval .mul (s.reg 28) ((execute (choose true) s).reg 43) = _
    rw [hx,lt,price]
    cases active true n j
    · rw [Bool.toNat_false,←Signed.enc_zero,Signed.mul,mul_zero];rfl
    · rw [Bool.toNat_true,←Signed.enc_one,Signed.mul,mul_one];rfl

theorem load_ok (h : Source s d r k f a n side) (label : s.mem (word b f) = word b j)
    (input : atPrice s a j side x) (hn : n < 2^b) (hj : j < 2^b) (mask : Bool) :
    let u := execute (load side mask) s
    Open u d r k ∧ u.mem = s.mem ∧ u.reg 43 = word b (active mask n j).toNat ∧
      u.reg 28 = Signed.enc b (price mask n j x) := by
  intro u
  let mid := execute [.load 34 30] s
  have tag : mid.reg 34 = word b j := by
    change s.mem (s.reg 30) = _
    rw [h.ptr,label]
  have key : (execute (fetch side) s).reg 28 = Signed.enc b x := by
    rw [fetch,execute_append]
    exact readPrice_eq (s:=mid) ⟨h.priceBase,h.stride,h.zero⟩ tag input
  refine ⟨?_,?_,?_⟩
  · cases side <;> cases mask <;>
      exact ⟨⟨h.one,h.zero,h.high,h.shift,h.mask,h.radixWord⟩,h.base,h.size⟩
  · cases side <;> cases mask <;> rfl
  · unfold u load
    rw [execute_append]
    refine choose_ok (s:=execute (fetch side) s) ?_ ?_ ?_ key hn hj _
    · cases side <;> exact h.one
    · cases side <;> exact tag
    · cases side <;> exact h.ordinary

theorem issue_exec (h : Source s d r xs.length f a n side)
    (label : s.mem (word b f) = word b j) (input : atPrice s a j side x)
    (hn : n < 2^b) (hj : j < 2^b) (mask : Bool)
    (bound : ∀ i, Clean b r (z i)) (fit : Clean b r x)
    (exactKeys : Exact b z xs) (words : Words s d xs) :
    ∃ t k, Exec (issue side mask) s k t ∧ k ≤ queryFee r+7 ∧ t.mem = s.mem ∧
      t.reg 43 = word b (active mask n j).toNat ∧
      t.reg 29 = word b (serial z (price mask n j x)) := by
  obtain ⟨current,mem,flag,key⟩ := load_ok h label input hn hj mask
  have clean : Clean b r (price mask n j x) := by
    unfold price;split
    · exact fit
    · unfold Clean at *;rw [Int.natAbs_zero];omega
  obtain ⟨u,k,e,hk,ans,fr⟩ := serialize current clean key bound exactKeys
    (by unfold Words;rw [mem];exact words)
  have len : (load side mask).length ≤ 7 := by cases side <;> cases mask <;> decide
  exact ⟨_,_,.seq (block_exec _ _) e,by omega,fr.trans mem,
    (preserved e (j:=43) (by decide)).trans flag,ans⟩

end WMI.GX.Net.Physical.Book.Link.Build.Ink
