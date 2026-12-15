import WMI.GXDictMeaning

/-!
# Scalar entry points for price access and serialisation

Read word 0 of a permanent record on the left or word 4 on the
right, undoing the negation in the right-hand price convention.
This is a direct tag lookup; it never scans other records.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Lane Rank WMI.Cost.Radix
variable {b p r a j n : ℕ} {x : ℤ} {s t : State b} {xs : List ℕ}
variable {z : Fin r → ℤ} {side : Bool}

def atPrice (s : State b) (a j : ℕ) (side : Bool) (x : ℤ) :=
  s.mem (word b (a+8*j+4*side.toNat)) = Signed.enc b (if side then -x else x)

structure Reader (s : State b) (a : ℕ) (side : Bool) : Prop where
  priceBase : s.reg 32 = word b (a+4*side.toNat)
  stride : s.reg 33 = word b 8
  zero : s.reg 14 = word b 0

def address : List Op := [.alu .mul 28 34 33,.alu .add 28 28 32,.load 28 28]
def readPrice (side : Bool) := address ++ if side then [.alu .sub 28 14 28] else []

theorem readPrice_eq (h : Reader s a side) (tag : s.reg 34 = word b j) (mem : atPrice s a j side x) :
    (execute (readPrice side) s).reg 28 = Signed.enc b x := by
  have get : (execute address s).reg 28 = Signed.enc b (if side then -x else x) := by
    change s.mem (Bin.eval .add (Bin.eval .mul (s.reg 34) (s.reg 33)) (s.reg 32)) = _
    rw [tag,h.stride,h.priceBase,timesWord,addWord,
      show j*8+(a+4*side.toNat) = a+8*j+4*side.toNat by omega]
    exact mem
  cases side
  · exact get
  · change Bin.eval .sub (s.reg 14) ((execute address s).reg 28) = _
    rw [h.zero,get,←Signed.enc_zero,Signed.sub,ite_eq_left rfl,sub_neg_eq_add,zero_add]

structure Open (s : State b) (p r n : ℕ) : Prop extends Constants s r where
  base : s.reg 10 = word b p
  size : s.reg 11 = word b n

def prepare := cutKey ++ [.mov 12 26]
def pack : List Op := [.alu .mul 29 25 18,.alu .add 29 29 27]
def query := Cmd.seq (block prepare) (.seq lookupKey (block pack))
def queryFee (r : ℕ) := 14*((2*r).log2+1)+11

theorem prepare_ok (h : Open s p r n) (fit : Clean b r x)
    (hx : s.reg 28 = Signed.enc b x) :
    let u := execute prepare s
    Request u p n (code b r x) ∧ u.reg 26 = word b (code b r x) ∧
      u.reg 27 = word b (low (radix r) x) := by
  obtain ⟨hi,lo⟩ := cut h.toConstants hx fit
  exact ⟨⟨h.base,h.size,hi,h.one,h.zero⟩,hi,lo⟩

theorem serialize (h : Open s p r xs.length) (fit : Clean b r x)
    (hx : s.reg 28 = Signed.enc b x) (bounds : ∀ i, Clean b r (z i))
    (exactKeys : Exact b z xs) (words : Words s p xs) :
    ∃ t k, Exec query s k t ∧ k ≤ queryFee r ∧
      t.reg 29 = word b (serial z x) ∧ t.mem = s.mem := by
  obtain ⟨req,_,lo⟩ := prepare_ok h fit hx
  have count := exactKeys.limit
  have small : xs.length < 2^b := by
    have := (radix_size r).1; unfold Clean at fit;omega
  obtain ⟨u,k,e,hk,ans,mem⟩ := lookup req (fun i z hz => words i z hz)
    exactKeys.1 fit.large small fit.quot.2.2
  rw [reading bounds fit exactKeys] at ans
  have power : u.reg 25 = word b (radix r) := (preserved e (j:=25) (by decide)).trans h.radixWord
  have lowBits := (preserved e (j:=27) (by decide)).trans lo
  refine ⟨_,_,.seq (block_exec _ _) (.seq e (block_exec _ _)),?_,?_,mem⟩
  · change 4+(k+2) ≤ queryFee r
    have : xs.length.log2 < (2*r).log2+1 := by
      by_cases e : xs.length=0
      · rw [e];exact Nat.succ_pos _
      · exact (Nat.log2_lt e).mpr (count.trans_lt Nat.lt_log2_self)
    unfold queryFee;omega
  · change Bin.eval .add (Bin.eval .mul (u.reg 25) (u.reg 18)) (u.reg 27) = _
    rw [power,lowBits,ans,timesWord,addWord]
    rfl

end WMI.GX.Net.Physical.Book.Link.Build
