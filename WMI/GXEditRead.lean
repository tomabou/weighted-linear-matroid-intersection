import WMI.GXRankStage
import WMI.SearchStackRAM

/-!
# Routing the actual accepted event words to permanent records

Registers 35 and 24 are exactly the parser tape base and length.
Only return events at an ordinary tag pass the guard. Both source
and target returns use the parity of the two-bit role code; a
retired singleton, marker, or probe never writes a key.
-/
namespace WMI.GX.Net.Physical.Book.Link.Edit
open WMI.RAM WMI.Search WMI.Search.Parser
open Rank (addWord timesWord nonzero)

variable {b a p n k top i g : ℕ} {s t : State b} {e : Event}

def recordId (side : Bool) (tag : ℕ) := 2*tag + side.toNat

def dest (n : ℕ) : Event → Option ℕ
  | .ret (.source i g) | .ret (.target i g) =>
    if g < n then some (recordId i g) else none
  | _ => none

def Size (b : ℕ) : Event → Prop
  | .ret v => label v < 2^b
  | _ => True

def init : List Op := [.mov 46 35,.mov 47 24,.lit 48 1,.lit 49 2,.lit 50 4,
  .lit 51 7,.lit 52 11,.lit 53 3,.lit 54 6]
def read : List Op := [.load 55 46,.alu .add 46 46 48,.load 56 46,.alu .add 46 46 48,
  .alu .lt 57 54 55,.alu .lt 58 55 52,.alu .mul 57 57 58,.alu .lt 58 56 140,
  .alu .mul 57 57 58]

structure Ready (s : State b) (a p n k top : ℕ) : Prop where
  src : s.reg 46 = word b p
  count : s.reg 47 = word b k
  one : s.reg 48 = word b 1
  two : s.reg 49 = word b 2
  four : s.reg 50 = word b 4
  seven : s.reg 51 = word b 7
  high : s.reg 52 = word b 11
  three : s.reg 53 = word b 3
  low : s.reg 54 = word b 6
  total : s.reg 140 = word b n
  clock : s.reg 226 = word b top
  base : s.reg 230 = word b a

structure Input (s : State b) (p : ℕ) (e : Event) : Prop where
  code : s.mem (word b p) = word b (Parser.kind e)
  data : s.mem (word b (p+1)) = word b (payload e)

theorem moved (h : Ready s a p n k top) : Ready (execute read s) a (p+2) n k top := by
  refine ⟨?_,h.count,h.one,h.two,h.four,h.seven,h.high,h.three,h.low,h.total,h.clock,h.base⟩
  change Bin.eval .add (Bin.eval .add (s.reg 46) (s.reg 48)) (s.reg 48) = _
  rw [h.src,h.one,addWord,addWord]

theorem loaded (h : Ready s a p n k top) (w : Input s p e) :
    (execute read s).reg 55 = word b (Parser.kind e) ∧ (execute read s).reg 56 = word b (payload e) := by
  constructor
  · change s.mem (s.reg 46) = _
    rw [h.src,w.code]
  · change s.mem (Bin.eval .add (s.reg 46) (s.reg 48)) = _
    rw [h.src,h.one,addWord,w.data]

theorem smallCode (e : Event) : Parser.kind e < 12 := by
  cases e with
  | ret v => rcases v with ⟨_|_,g⟩|⟨_|_,g⟩ <;> norm_num [Parser.kind]
  | reject i g | enter i g | expose i g => cases i <;> norm_num [Parser.kind]
  | marker | success => norm_num [Parser.kind]

theorem selected (h : Ready s a p n k top) (w : Input s p e) (wide : 11 < 2^b)
    (hn : n < 2^b) (fit : Size b e) :
    (execute read s).reg 57 = word b (dest n e).isSome.toNat := by
  let u := execute read s
  change Bin.eval .mul (Bin.eval .mul (Bin.eval .lt (s.reg 54) (u.reg 55))
    (Bin.eval .lt (u.reg 55) (s.reg 52))) (Bin.eval .lt (u.reg 56) (s.reg 140)) = _
  unfold u
  have x := loaded h w
  have hk : Parser.kind e < 2^b := by have := smallCode e;omega
  rw [h.low,h.high,h.total,x.1,x.2]
  simp only [Bin.eval,word_exact (by omega : 6 < 2^b),word_exact wide,word_exact hk,
    word_exact hn]
  cases e with
  | ret v =>
    rw [show (word b (payload (.ret v))).val = payload (.ret v) from word_exact fit]
    rcases v with ⟨_|_,g⟩|⟨_|_,g⟩ <;> by_cases hg : g<n <;>
      simp [Parser.kind,payload,label,dest,hg,Nat.mod_eq_of_lt (by omega : 1 < 2^b)]
  | marker | success => simp [Parser.kind,dest]
  | reject i g | enter i g | expose i g => cases i <;> simp [Parser.kind,dest]

theorem dest_ok (h : dest n e = some i) :
    i = 2*payload e + ((Parser.kind e - 7) &&& 1) ∧ i < 2*n ∧ 7 ≤ Parser.kind e := by
  cases e <;> try contradiction
  case ret v =>
    rcases v with ⟨_|_,g⟩|⟨_|_,g⟩ <;>
      simp only [dest,recordId,Bool.toNat_false,Bool.toNat_true] at h <;>
      split at h <;> first | contradiction | (obtain rfl := Option.some.inj h; exact ⟨by simp [Parser.kind,payload,label],by omega,by norm_num [Parser.kind]⟩)

end WMI.GX.Net.Physical.Book.Link.Edit
