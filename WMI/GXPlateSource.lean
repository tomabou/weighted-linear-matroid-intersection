import WMI.GXPlateLoop

/-!
# Source descriptors, encoded directly from the current forward tape

One real RAM lookup per source. On the right a withdrawn singleton
shadow emits a zero flag, so no activation reads its relaxed row.
The left singleton source is deliberately not disabled.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate
open WMI.RAM Rank Lane Lane.Stream Ink
variable {E K : Type} {b r f p z w N i k D a n j : ℕ} {s t : State b}
variable {side : Bool} {G : Book E K r b} {u : Exchange.Pointers}
variable {tag : ℕ → ℕ} {value : ℕ → ℤ} {xs : List ℕ} {base : Fin r → ℤ}

def roles (s : Bool) : Bank := (s,s)
def layout : List Reg := [43,57,58,29,59,60,61,62,63,39]
def source (side : Bool) := loop (issue side side) layout

structure Header (G : Book E K r b) (side : Bool) (s : State b) (m q : ℕ) : Prop where
  price : (s.reg 57).val = (G.space.plan (target side)).atP 0 (fixed (target side))
  trigger : (s.reg 58).val = (G.space.plan (target side)).atP 0 101
  lo : (s.reg 59).val = G.space.lo (target side)
  count : (s.reg 60).val = packets (extent G.labels.length r (target side)) b
  avail : (s.reg 62).val = m
  jump : (s.reg 63).val = q
  step : (s.reg 39).val = planes r

def Read (G : Book E K r b) (side : Bool) (m q z v : ℕ) (onFlag : Bool) (s : State b) :=
  Header G side s m q ∧ s.reg 61 = word b z ∧ s.reg 43 = word b onFlag.toNat ∧
    s.reg 29 = word b v

theorem generate {m q : ℕ} (head : Header G side s m q)
    (opn : Open s D r xs.length) (load : Reader s a side)
    (count : s.reg 40 = word b n)
    (src : Tape s D f a N r side tag value) (hn : n < 2^b)
    (bound : ∀ i, Clean b r (base i)) (keys : Exact b base xs)
    (words : Words s D xs) (data : D+2*r ≤ p) (room : p < 2^b) :
    Generates (issue side side) s f p z w N (queryFee r+7)
      (fun i => Read G side m q (z+w*i)
        (serial base (Ink.price side n (tag i) (value i))) (active side n (tag i))) := by
  intro i lt v pre cur
  have src' := src.keep (t:=v) (by omega) (fun x hx => pre.mem x (by omega))
  have := keys.limit
  have words' : Words v D xs := words.keep (by omega) (fun x _ hx => pre.mem x (by omega))
  have args : Source v D r xs.length (f+i) a n side := by
    refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,cur.ptr,?_⟩
    all_goals rw [pre.reg _ (by decide)]
    all_goals first | exact opn.one | exact opn.zero | exact opn.high | exact opn.shift |
      exact opn.mask | exact opn.radixWord | exact opn.base | exact opn.size |
      exact load.priceBase | exact load.stride | exact count
  have := src.price i lt
  obtain ⟨t,k,e,lim,mem,flag,key⟩ :=
    issue_exec args (src'.read i lt) (src'.cell i lt) hn (by omega) side
      bound (src'.fit i lt) keys words'
  have fr := frame e (issue_checked side side)
  refine ⟨_,_,e,lim,mem,⟨?_,?_,?_,?_,?_,?_,?_⟩,(fr 61 (by decide)).trans cur.zero,flag,key⟩
  all_goals rw [fr _ (by decide),pre.reg _ (by decide)]
  all_goals first | exact head.price | exact head.trigger | exact head.lo | exact head.count |
    exact head.avail | exact head.jump | exact head.step

theorem encode {m q : ℕ} (head : Header G side s m q)
    (opn : Open s D r xs.length) (load : Reader s a side)
    (count : s.reg 40 = word b n) (cur : Cursor s f p z w N)
    (src : Tape s D f a N r side tag value) (hn : n < 2^b)
    (bound : ∀ i, Clean b r (base i)) (keys : Exact b base xs)
    (words : Words s D xs) (data : D+2*r ≤ p) (room : p+10*N < 2^b) :
    ∃ t l, Exec (source side) s l t ∧ l ≤ fee (queryFee r+7) N ∧
      Preserves s t p N ∧ Records layout t p N
        (fun i => Read G side m q (z+w*i)
          (serial base (Ink.price side n (tag i) (value i))) (active side n (tag i))) := by
  exact populate (generate head opn load count src hn bound keys words data (by omega))
    (by cases side <;> decide) (by cases side <;> decide)
    rfl (by decide) room cur

theorem unpack {m q v : ℕ} {onFlag : Bool}
    (h : Row layout s p (Read G side m q z v onFlag)) (width : planes r ≤ b)
    (small : v < 2^planes r)
    (first : z + packets (extent G.labels.length r (target side)) b*q < G.space.lo (target side))
    (second : m + packets (extent G.labels.length r (target side)) b*planes r <
      G.space.lo (target side)) :
    Desc.field s p 0 = word b onFlag.toNat ∧
      Desc.PackedFields G (target side) s p ⟨z,m,q,planes r⟩ v := by
  obtain ⟨t,⟨head,zero,flag,key⟩,fields⟩ := h
  have low : G.space.lo (target side) < 2^b := by
    exact (head.lo ▸ (t.reg 59).isLt : G.space.lo (target side) < 2^b)
  refine ⟨(fields 0 43 rfl).trans flag,(congrArg Fin.val (fields 1 57 rfl)).trans head.price,
    (congrArg Fin.val (fields 2 58 rfl)).trans head.trigger,?_,
    (congrArg Fin.val (fields 4 59 rfl)).trans head.lo,
    (congrArg Fin.val (fields 5 60 rfl)).trans head.count,?_,
    (congrArg Fin.val (fields 7 62 rfl)).trans head.avail,
    (congrArg Fin.val (fields 8 63 rfl)).trans head.jump,
    (congrArg Fin.val (fields 9 39 rfl)).trans head.step,first,second⟩
  · rw [fields 3 29 rfl,key,word_exact (small.trans_le (Nat.pow_le_pow_right (by decide) width))]
  · rw [fields 6 61 rfl,zero,word_exact (by omega : z < 2^b)]

end WMI.GX.Net.Physical.Book.Link.Build.Plate
