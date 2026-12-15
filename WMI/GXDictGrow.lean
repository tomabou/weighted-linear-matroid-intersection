import WMI.GXDictQuery

/-!
# Loading both keys of a basic price

The second insertion uses the saved biased quotient; in particular
the previous RAM pass is not allowed to change registers 13, 14 or
26. The combined write footprint includes the next two free words.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Lane Rank WMI.Cost.Radix

variable {b p r a j n f : ℕ} {x : ℤ} {s t : State b} {xs : List ℕ}
variable {side : Bool}

def grow (b r : ℕ) (x : ℤ) (xs : List ℕ) :=
  slide (bias b r (quotient r x - 1)) (slide (code b r x) xs)

def matchesKey (b r : ℕ) (x : ℤ) (v : ℕ) :=
  v = bias b r (quotient r x) ∨ v = bias b r (quotient r x - 1)

theorem grow_mem (b r : ℕ) (x : ℤ) (xs : List ℕ) (v : ℕ) :
    v ∈ grow b r x xs ↔ v ∈ xs ∨ matchesKey b r x v := by
  simp only [grow,slide_mem,matchesKey,code];tauto

theorem grow_span (b r : ℕ) (x : ℤ) (xs : List ℕ) :
    (grow b r x xs).length ≤ xs.length + 2 := by
  have := (slide_span (code b r x) xs).2
  exact (slide_span _ _).2.trans (Nat.succ_le_succ this)

theorem grow_order (b r : ℕ) (x : ℤ) (h : xs.Pairwise (· < ·)) :
    (grow b r x xs).Pairwise (· < ·) := slide_sort _ (slide_sort _ h)

def pairIns := Cmd.seq (block prepare) (.seq ins (.seq (.op (.alu .sub 12 26 13)) ins))

theorem grow_exec (h : Open s p r xs.length) (fit : Clean b r x)
    (hx : s.reg 28 = Signed.enc b x) (words : Words s p xs)
    (room : p+xs.length+2 < 2^b) :
    ∃ t k, Exec pairIns s k t ∧ k ≤ 34*(xs.length+2) ∧
      t.reg 11 = word b (grow b r x xs).length ∧ Words t p (grow b r x xs) ∧
      Frame s t p (xs.length+2) := by
  obtain ⟨req,hi,_⟩ := prepare_ok h fit hx
  obtain ⟨u,k,e,hk,sz,ws,fr⟩ := insertKey req (fun i z hz => words i z hz) (by omega)
    fit.quot.2.2
  have u26 := (preserved e (j:=26) (by decide)).trans hi
  have u13 := (preserved e (j:=13) (by decide)).trans req.one
  let v := Op.exec (.alu .sub 12 26 13) u
  have next : Request v p (slide (code b r x) xs).length (bias b r (quotient r x-1)) := by
    refine ⟨(preserved e (j:=10) (by decide)).trans req.base,sz,?_,u13,
      (preserved e (j:=14) (by decide)).trans req.zero⟩
    change Bin.eval .sub (u.reg 26) (u.reg 13) = _
    rw [u26,u13,←fit.pred,dec (by rw [fit.pred];exact fit.quot.2.2)]
  have lim := (slide_span (code b r x) xs).2
  obtain ⟨t,l,et,hl,size,whole,fr'⟩ := insertKey next (fun i z hz => ws i z hz)
    (by omega) (by have := fit.pred;have := fit.quot.2.2;omega)
  refine ⟨_,_,.seq (block_exec _ _) (.seq e (.seq .op et)),?_,size,whole,?_⟩
  · change 4+(k+(1+l)) ≤ 34*(xs.length+2);omega
  · intro z hz
    exact (fr' z (by omega)).trans (fr z (by omega))

def fetch (side : Bool) := [.load 34 30] ++ readPrice side
def nextBasic : List Op := [.alu .add 30 30 13,.alu .sub 31 31 13]
def addBasic (side : Bool) := Cmd.seq (block (fetch side)) (.seq pairIns (block nextBasic))
def visitFee (r : ℕ) := 34*(2*r+2)+9

structure Visiting (s : State b) (p r n f a j : ℕ) (side : Bool) : Prop
    extends Open s p r n, Reader s a side where
  ptr : s.reg 30 = word b f
  rest : s.reg 31 = word b j

theorem visit (h : Visiting s p r xs.length f a (n+1) side)
    (addr : s.mem (word b f) = word b j)
    (key : atPrice s a j side x) (fit : Clean b r x) (words : Words s p xs)
    (room : p+xs.length+2 < 2^b) (size : xs.length ≤ 2*r) (count : n+1 < 2^b) :
    ∃ t k, Exec (addBasic side) s k t ∧ k ≤ visitFee r ∧
      Visiting t p r (grow b r x xs).length (f+1) a n side ∧ Words t p (grow b r x xs) ∧
      Frame s t p (xs.length+2) := by
  let g := execute [.load 34 30] s
  have tag : g.reg 34 = word b j := by change s.mem (s.reg 30) = _; rw [h.ptr,addr]
  have hk : (execute (fetch side) s).reg 28 = Signed.enc b x := by
    rw [fetch,execute_append]
    exact readPrice_eq (s:=g) ⟨h.priceBase,h.stride,h.zero⟩ tag key
  have start : Open (execute (fetch side) s) p r xs.length := by
    cases side <;> exact ⟨⟨h.one,h.zero,h.high,h.shift,h.mask,h.radixWord⟩,h.base,h.size⟩
  have same : (execute (fetch side) s).mem = s.mem := by cases side <;> rfl
  obtain ⟨u,k,e,fee,sz,table,fr⟩ := grow_exec start fit hk
    (fun i z hz => by rw [same];exact words i z hz) room
  have reg (i : Reg) (hi : i.val = 10 ∨ 13 ≤ i.val ∧ i.val ≤ 14 ∨
      22 ≤ i.val ∧ i.val ≤ 25 ∨ 30 ≤ i.val ∧ i.val ≤ 33) : u.reg i = s.reg i := by
    let can := fun j : Reg => decide (j.val = 11 ∨ j.val = 12 ∨ 15 ≤ j.val ∧ j.val ≤ 19 ∨
      26 ≤ j.val ∧ j.val ≤ 28 ∨ j.val = 34)
    exact frame (Exec.seq (block_exec (fetch side) s) e) (f:=can)
      (by cases side <;> decide) _ (by simp only [can,decide_eq_false_iff_not];omega)
  have one := (reg 13 (by decide)).trans h.one
  refine ⟨_,_,.seq (block_exec _ _) (.seq e (block_exec _ _)),?_,
    ⟨⟨⟨one,(reg 14 (by decide)).trans h.zero,(reg 22 (by decide)).trans h.high,
      (reg 23 (by decide)).trans h.shift,(reg 24 (by decide)).trans h.mask,
      (reg 25 (by decide)).trans h.radixWord⟩,(reg 10 (by decide)).trans h.base,sz⟩,
      (reg 32 (by decide)).trans h.priceBase,(reg 33 (by decide)).trans h.stride,?_,?_⟩,
    fun i z hz => table i z hz,fun z hz => (fr z hz).trans (congrFun same z)⟩
  · have len : (fetch side).length ≤ 5 := by cases side <;> decide
    have : nextBasic.length = 2 := rfl
    unfold visitFee;omega
  · change Bin.eval .add (u.reg 30) (u.reg 13) = _
    rw [one,reg 30 (by decide),h.ptr,addWord]
  · change Bin.eval .sub (u.reg 31) (u.reg 13) = _
    rw [one,reg 31 (by decide),h.rest,dec count]

end WMI.GX.Net.Physical.Book.Link.Build
