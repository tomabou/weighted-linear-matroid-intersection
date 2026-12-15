import WMI.GXInkLoop

/-!
# One fixed dictionary build followed by a target sweep

By convention left targets are free slots; right targets are basis
slots. A register retains the corresponding start of the forward
slice. Dictionary writes and the two target arrays are disjoint.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Ink
open WMI.RAM Lane Lane.Stream Rank

variable {b p m N i d a n f r k : ℕ} {side : Bool}
variable {s t : State b} {z : Fin r → ℤ} {xs : List ℕ}
variable {tag : ℕ → ℕ} {val : ℕ → ℤ}

def target (side : Bool) : Bank := (side,!side)
def startAt (f r : ℕ) (side : Bool) := if side then f else f+r
def first (side : Bool) : Op := if side then .mov 55 30 else .alu .add 55 30 31
def bridge (side : Bool) : List Op := [.mov 30 55,.mov 31 (if side then 52 else 40),
  .lit 37 0,.alu .sub 54 36 54]
def program (side : Bool) := Cmd.seq (.op (first side))
  (.seq (construct side) (.seq (block (bridge side)) (loop side (!side))))

structure Feed (s : State b) (d r f a p m n : ℕ) : Prop extends Build.Input s d r f a where
  cursor : s.reg 36 = word b m
  lanes : s.reg 38 = word b b
  width : s.reg 39 = word b (planes r)
  labels : s.reg 40 = word b n
  rank : s.reg 52 = word b r
  mask : s.reg 54 = word b p

def modifies (j : Reg) := decide ((11 ≤ j.val ∧ j.val ≤ 34) ∨
  j.val=188 ∨ j.val=190 ∨ j.val=201)

theorem construct_checked (side : Bool) : check modifies (construct side) = true := by
  cases side <;> decide

theorem fromBuild (h : Feed s d r f a p m n) (side : Bool)
    (run : Exec (construct side) ((first side).exec s) k t)
    (post : Visiting t d r xs.length (f+r) a 0 side)
    (H : Room b p m (extent n r (target side)) (planes r)) :
    let v := execute (bridge side) t
    Tools v d r xs.length a n p m side ∧
      Atlas.Cursor v (startAt f r side) (extent n r (target side)) m (planes r) 0 ∧
      v.mem = t.mem := by
  intro v
  have fr := frame run (construct_checked side)
  have num : t.reg 40 = word b n :=
    (fr 40 (by decide)).trans (by cases side <;> exact h.labels)
  have base : t.reg 36 = word b m :=
    (fr 36 (by decide)).trans (by cases side <;> exact h.cursor)
  have ptr : t.reg 55 = word b (startAt f r side) := by
    rw [fr 55 (by decide)]
    cases side
    · change Bin.eval .add (s.reg 30) (s.reg 31) = _
      rw [h.fwd,h.count,addWord];rfl
    · exact h.fwd
  have token : t.reg 54 = word b p :=
    (fr 54 (by decide)).trans (by cases side <;> exact h.mask)
  refine ⟨⟨⟨⟨post.one,post.zero,post.high,post.shift,post.mask,post.radixWord⟩,
    post.base,post.size⟩,post.priceBase,post.stride,num,?_⟩,⟨post.one,post.zero,ptr,?_,?_,
    by rw [Nat.zero_mod];rfl,(fr 38 (by decide)).trans (by cases side <;> exact h.lanes),
    (fr 39 (by decide)).trans (by cases side <;> exact h.width)⟩,rfl⟩
  · change Bin.eval .sub (t.reg 36) (t.reg 54) = _
    rw [base,token,WMI.Search.Parser.sub (by have := H.split;omega) (by have := H.high;omega)]
  · cases side
    · exact num
    · exact (fr 52 (by decide)).trans h.rank
  · rw [Atlas.loc,Nat.zero_div,Nat.zero_mul,Nat.add_zero];exact base

theorem Tape.outer (h : Tape s d f a N r side tag val) (le : d ≤ p) :
    Tape s p f a N r side tag val :=
  ⟨h.low.trans le,fun i hi => (h.price i hi).trans le,h.read,h.cell,h.fit⟩

theorem run (h : Feed s d r f a p m n) (side : Bool)
    (H : Room b p m (extent n r (target side)) (planes r))
    (ag : Agenda s d r f a side (List.ofFn z))
    (src : Tape s d (startAt f r side) a (extent n r (target side)) r side tag val)
    (hn : n < 2^b) (hb : bits r < b) (space : d+2*r ≤ p)
    (bound : ∀ i, Clean b r (z i)) :
    ∃ t k, Exec (program side) s k t ∧
      k ≤ buildFee r + total r (extent n r (target side)) + 5 ∧
      (∃ u, Frame s u d (2*r) ∧ Away u t p m (extent n r (target side)) (planes r)) ∧
      (∀ j < extent n r (target side), H.Live t j
       (serial z (price (!side) n (tag j) (val j))) (active (!side) n (tag j))) ∧
      ∃ xs : List ℕ, Words t d xs ∧ Exact b z xs ∧ Open t d r xs.length ∧ Reader t a side := by
  have cap : p < 2^b := by have := H.split;have := H.high;omega
  have args : Build.Input ((first side).exec s) d r f a := by
    cases side <;> exact ⟨h.dict,h.fwd,h.count,h.prices⟩
  have same : ((first side).exec s).mem = s.mem := by cases side <;> rfl
  obtain ⟨u,k,xs,e,hk,stage,words,exactKeys,fr⟩ := constructed args hb (by omega : d+2*r < 2^b)
    (z:=z) (side:=side) (by unfold Agenda atPrice;rw [same];exact ag)
  have full : Frame s u d (2*r) := fun x hx => (fr x hx).trans (congrFun same x)
  obtain ⟨tool,cur,mem⟩ := fromBuild (xs:=xs) h side e stage H
  have before : Tape (execute (bridge side) u) p (startAt f r side) a
      (extent n r (target side)) r side tag val :=
    (src.keep (by omega) (fun x hx => (congrFun mem x).trans (full _ (.inl hx)))).outer (by omega)
  have data : d+xs.length ≤ p := by have := exactKeys.limit;omega
  obtain ⟨t,l,et,hl,low,live,reg⟩ := sweep tool H cur before hn (!side) bound exactKeys
    (by unfold Words;rw [mem];exact words) data
  refine ⟨_,_,.seq .op (.seq e (.seq (block_exec _ _) et)),?_,
    ⟨u,full,fun x ha hm => (low x ha hm).trans (congrFun mem x)⟩,live,xs,
    ?_,exactKeys,⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change 1+(k+(4+l)) ≤ _;omega
  · exact words.keep (by omega)
      (fun x _ hx => (low.low H x (hx.trans_le data)).trans (congrFun mem x))
  all_goals rw [reg _ (by decide)]
  all_goals first | exact tool.one | exact tool.zero | exact tool.high | exact tool.shift |
    exact tool.mask | exact tool.radixWord | exact tool.base | exact tool.size |
    exact tool.priceBase | exact tool.stride

end WMI.GX.Net.Physical.Book.Link.Build.Ink
