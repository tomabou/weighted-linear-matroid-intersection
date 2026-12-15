import WMI.GXFormScript
import WMI.GXRack
import WMI.GXPlateGrid
import WMI.GXPlateMate

/-!
# Scalar formulas for every header word

Only the coordinate and three persistent tape bases are dynamic input
addresses. There is no instruction for a tuple lookup, shape oracle,
or even division. The two previously computed packet counts are
reused by both the header formulas and the main search.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream
variable {r n b q x a y k : ℕ} {s t : State b} {F : Bool → ℕ}

instance : Add Expr := ⟨Expr.binary true⟩
instance : Mul Expr := ⟨Expr.binary false⟩
instance (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩

def env (r n b x a y : ℕ) (F : Bool → ℕ) : Param → ℕ
  | .labels => n | .rank => r | .width => planes r
  | .rows => packets r b | .cols => packets n b | .bits => b
  | .coord => x | .key => a | .weight => y | .left => F false | .right => F true

structure Header (s : State b) (r n x a y : ℕ) (F : Bool → ℕ) (top : ℕ) : Prop where
  args : Given s (env r n b x a y F)
  high : s.reg 226 = word b top
  lead : (s.reg 1).val = 2^((b-1).log2)

theorem Header.keep (h : Header s r n x a y F k) (hold : Stable s t) :
    Header t r n x a y F k :=
  ⟨hold.given h.args,(hold 226 (by unfold Safe;decide) (by decide)).trans h.high,
    (congrArg Fin.val (hold 1 (by unfold Safe;decide) (by decide))).trans h.lead⟩

def size : Expr := .input .labels
def rank : Expr := .input .rank
def w : Expr := .input .width
def coord : Expr := .input .coord
def key : Expr := .input .key
def wt : Expr := .input .weight
def fwd (side : Bool) : Expr := if side then .input .right else .input .left
def count (free : Bool) : Expr := if free then .input .cols else .input .rows
def dict := coord+8*(size+rank)
def deckBase := dict+2*rank
def deck (a : Bank) := deckBase+(if a.1 then 10*(rank+size) else 0)+
  (if a.2 then 10*rank else 0)
def maskBase := deckBase+20*(rank+size)
def maskWords (side : Bool) := count (!side)*w
def mask (side : Bool) := maskBase+(if side then maskWords false else 0)
def supportBase := maskBase+maskWords false+maskWords true
def pitch (q : ℕ) (side : Bool) := count (!side)*Expr.lit q
def length (q : ℕ) (side : Bool) := (if side then size else rank)*pitch q side+Expr.lit q+1
def support (q : ℕ) (side : Bool) := supportBase+(if side then length q false else 0)
def arena (q : ℕ) := supportBase+length q false+length q true+1
def page (free : Bool) := (count free+1)*w
def widthE := 0+6*page true+count true
def lo (q : ℕ) (a : Bank) := arena q + Expr.lit (number a)*widthE
def dist (q : ℕ) (a : Bank) := lo q a+3*page a.2
def serial (q : ℕ) (a : Bank) (u : Reg) :=
  lo q a+Expr.lit (u.val-100)*page a.2
def time (q : ℕ) := arena q+4*widthE
def reserve := 3*(size+rank)+2
def limit (q : ℕ) := time q+w+4*reserve
def work (q : ℕ) (a : Bank) := time q+w+Expr.lit (number a)*reserve
def out (q : ℕ) (a : Bank) := work q a+1+2*count a.2

theorem width_eq (hn : r ≤ n) : width n r b = endAddr 0 (packets n b) (planes r) := by
  have h := monotone (b:=b) hn
  have := Nat.mul_le_mul_right (planes r) (Nat.add_le_add_right h 1)
  unfold width endAddr span
  apply max_eq_left
  omega

theorem lo_eq {u : Bank} (T : Rack.Layout) (h : T = ⟨n,r,b,q,x⟩) (hn : r ≤ n) :
    (lo q u).eval (env r n b x a y F) = Physical.start T.base n r b u := by
  subst T
  rw [Physical.start,width_eq hn]
  rfl

end WMI.GX.Net.Physical.Book.Link.Build.Form
