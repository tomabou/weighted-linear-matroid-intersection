import WMI.GXDictInsert
import WMI.SearchStackRAM

/-!
# Bisection on resident distinct quotient keys

A missing key returns the fixed sentinel one greater than the number
of distinct keys in the **original** array. Subranges are represented
by a moving pointer and a remaining length, not copied slices.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Rank

variable {b p x y m n i a : ℕ} {s : State b} {xs ys : List ℕ}

def seek (x i a : ℕ) (xs : List ℕ) := if x ∈ xs then i+xs.idxOf x else a

theorem seek_split (hs : (xs ++ y :: ys).Pairwise (· < ·)) (x i a : ℕ) :
    seek x i a (xs ++ y::ys) =
      if x=y then i+xs.length else if x<y then seek x i a xs
      else seek x (i+(xs.length+1)) a ys := by
  have hl : ∀ u ∈ xs, u < y := fun u hu =>
    (List.pairwise_append.mp hs).2.2 u hu y (by simp)
  have hr := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1
  rcases lt_trichotomy x y with h|h|h
  · have na : x ∉ y :: ys := by
      intro hc
      rcases List.mem_cons.mp hc with e|e
      · omega
      · exact h.not_ge (hr _ e).le
    rw [ite_eq_right h.ne,ite_eq_left h,seek,seek]
    have eq : x ∈ xs ++ y::ys ↔ x ∈ xs := by rw [List.mem_append,or_iff_left na]
    by_cases he : x ∈ xs
    · rw [ite_eq_left (eq.mpr he),ite_eq_left he,List.idxOf_append_of_mem he]
    · rw [ite_eq_right (he ∘ eq.mp),ite_eq_right he]
  · subst y
    rw [ite_eq_left rfl,seek,ite_eq_left (by simp),
      List.idxOf_append_of_notMem (by exact fun h => (lt_irrefl _ (hl _ h))),
      List.idxOf_cons_self,Nat.add_zero]
  · have ne : x ∉ xs := fun e => h.not_ge (hl _ e).le
    rw [ite_eq_right h.ne',ite_eq_right h.not_gt,seek,seek]
    simp only [List.mem_append,ne,List.mem_cons,h.ne',false_or,
      List.idxOf_append_of_notMem ne,List.idxOf_cons_ne _ h.ne]
    split <;> omega

def seekBoot : List Op := [.mov 15 10,.mov 16 11,.mov 17 14,.alu .add 18 11 13]
def readMid : List Op := [.alu .shr 19 16 13,.alu .add 20 15 19,.load 20 20,.alu .eq 21 12 20]
def accept : List Op := [.alu .add 18 17 19,.mov 16 14]
def larger : List Op := [.alu .add 19 19 13,.alu .add 15 15 19,.alu .sub 16 16 19,
  .alu .add 17 17 19]
def miss := Cmd.seq (.op (.alu .lt 21 12 20)) (.branch 21 (.op (.mov 16 19)) (block larger))
def probe := Cmd.seq (block readMid) (.branch 21 (block accept) miss)
def lookupKey := Cmd.seq (block seekBoot) (.loop 16 probe)

structure Seeking (s : State b) (p n x i a : ℕ) : Prop where
  key : s.reg 12 = word b x
  one : s.reg 13 = word b 1
  zero : s.reg 14 = word b 0
  cursor : s.reg 15 = word b p
  left : s.reg 16 = word b n
  pos : s.reg 17 = word b i
  out : s.reg 18 = word b a

theorem readMid_ok (h : Seeking s p n x i a) (head : s.mem (word b (p+m)) = word b y)
    (hb : 1 < b) (fit : n < 2^b) (hx : x < 2^b) (hy : y < 2^b) (hm : m = n/2) :
    let t := execute readMid s
    t.reg 19 = word b m ∧ t.reg 20 = word b y ∧ t.reg 21 = word b (if x=y then 1 else 0) := by
  intro t
  have val : t.reg 19 = word b m := by
    change Bin.eval .shr (s.reg 16) (s.reg 13) = _
    rw [h.left,h.one,Bin.eval,word_exact fit,word_exact (hb.trans Nat.lt_two_pow_self),
      ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one,hm]
  have get : t.reg 20 = word b y := by
    change s.mem (Bin.eval .add (s.reg 15) (t.reg 19)) = _
    rw [h.cursor,val,addWord,head]
  refine ⟨val,get,?_⟩
  change Bin.eval .eq (s.reg 12) (t.reg 20) = _
  rw [h.key,get,Bin.eval,word_exact hx,word_exact hy]

theorem goHigh (h : Seeking s p n x i a) (v : s.reg 19 = word b m)
    (fit : n < 2^b) (hm : m < n) :
    Seeking (execute larger s) (p+(m+1)) (n-(m+1)) x (i+(m+1)) a := by
  let t := execute larger s
  have step : t.reg 19 = word b (m+1) := by
    change Bin.eval .add (s.reg 19) (s.reg 13) = _
    rw [v,h.one,addWord]
  refine ⟨h.key,h.one,h.zero,?_,?_,?_,h.out⟩
  · change Bin.eval .add (s.reg 15) (t.reg 19) = _
    rw [step,h.cursor,addWord]
  · change Bin.eval .sub (s.reg 16) (t.reg 19) = _
    rw [step,h.left,WMI.Search.Parser.sub hm fit]
  · change Bin.eval .add (s.reg 17) (t.reg 19) = _
    rw [step,h.pos,addWord]

end WMI.GX.Net.Physical.Book.Link.Build
