import WMI.GXDictInit
import WMI.PackedWalk

/-! # Actual quotient and predecessor tapes from the permanent basis
Input records are read via live forward labels. The high-price
quotient keys are not assumed small in the local rank. -/
namespace WMI.PivotCache.Rebase.Register.Preflight.Pairs
open WMI.RAM WMI.Packed.Walk
open WMI.GX.Net.Physical.Book.Link.Rank (dec)
open WMI.GX.Net.Physical.Book.Link WMI.GX.Net.Physical.Book.Link.Build

variable {b r a i n p q d f j : ℕ} {s t : State b} {side : Bool}
  {x : ℤ} {ys : List ℤ}

def take (side : Bool) := fetch side ++ cutKey ++ [.alu .sub 27 26 13]
def write : List Op :=
  [.store 36 35,.store 37 26,
   .alu .add 36 36 13,.alu .add 37 37 13,.alu .add 35 35 13,
   .store 36 35,.store 37 27,
   .alu .add 36 36 13,.alu .add 37 37 13,.alu .add 35 35 13,
   .alu .add 30 30 13,.alu .sub 31 31 13]
def item (side : Bool) := Cmd.seq (block (take side)) (block write)
def loop (side : Bool) := Cmd.loop 31 (item side)

structure Point (s : State b) (r a f n i p q : ℕ) (side : Bool) : Prop
    extends Constants s r, Reader s a side where
  scan : s.reg 30=word b f
  rest : s.reg 31=word b n
  index : s.reg 35=word b i
  tape : s.reg 36=word b p
  keys : s.reg 37=word b q

structure Here (s : State b) (r i p q : ℕ) (x : ℤ) : Prop where
  ix : s.mem (word b p)=word b i
  val : s.mem (word b q)=word b (code b r x)
  ix' : s.mem (word b (p+1))=word b (i+1)
  val' : s.mem (word b (q+1))=word b (bias b r (quotient r x-1))

def Built (s : State b) (r i p q : ℕ) (ys : List ℤ) :=
  ∀ j z, ys[j]?=some z → Here s r (i+2*j) (p+2*j) (q+2*j) z

def Aside (s t : State b) (p q n : ℕ) :=
  ∀ z : Word b, (z.val<p ∨ p+n≤z.val) → (z.val<q ∨ q+n≤z.val) → t.mem z=s.mem z

theorem load (h : Point s r a f n i p q side) (addr : s.mem (word b f)=word b j)
    (key : atPrice s a j side x) (fit : Clean b r x) :
    let t := execute (take side) s
    Point t r a f n i p q side ∧ t.mem=s.mem ∧ t.reg 26=word b (code b r x) ∧
      t.reg 27=word b (bias b r (quotient r x-1)) := by
  let g := execute [.load 34 30] s
  have tag : g.reg 34 = word b j := by change s.mem (s.reg 30) = _; rw [h.scan,addr]
  have hk : (execute (fetch side) s).reg 28 = Signed.enc b x := by
    rw [fetch,execute_append]
    exact readPrice_eq (s:=g) ⟨h.priceBase,h.stride,h.zero⟩ tag key
  have B : Constants (execute (fetch side) s) r := by
    cases side <;> exact ⟨h.one,h.zero,h.high,h.shift,h.mask,h.radixWord⟩
  have val := (cut B hk fit).1
  intro t
  refine ⟨?_,?_,?_,?_⟩
  · cases side <;> exact
      ⟨⟨h.one,h.zero,h.high,h.shift,h.mask,h.radixWord⟩,h.priceBase,h.stride,
        h.scan,h.rest,h.index,h.tape,h.keys⟩
  · cases side <;> rfl
  · unfold t take;rw [execute_append,execute_append];exact val
  · unfold t take;rw [execute_append,execute_append]
    change Bin.eval .sub ((execute cutKey (execute (fetch side) s)).reg 26)
      ((execute (fetch side) s).reg 13)=_
    rw [B.one,val,←fit.pred,dec (by rw [fit.pred];exact fit.quot.2.2)]

theorem wrote (h : Point s r a f (n+1) i p q side) (cnt : n+1<2^b)
    (hp : p+2≤q) (hq : q+2<2^b)
    (first : s.reg 26=word b (code b r x))
    (second : s.reg 27=word b (bias b r (quotient r x-1))) :
    let t := execute write s
    Point t r a (f+1) n (i+2) (p+2) (q+2) side ∧ Here t r i p q x ∧
      Aside s t p q 2 := by
  intro t
  have mem (z : Word b) : t.mem z=
      if z=word b (q+1) then word b (bias b r (quotient r x-1)) else
      if z=word b (p+1) then word b (i+1) else
      if z=word b q then word b (code b r x) else
      if z=word b p then word b i else s.mem z := by
    change (if z=Bin.eval .add (s.reg 37) (s.reg 13) then s.reg 27 else
      if z=Bin.eval .add (s.reg 36) (s.reg 13) then Bin.eval .add (s.reg 35) (s.reg 13) else
      if z=s.reg 37 then s.reg 26 else
      if z=s.reg 36 then s.reg 35 else s.mem z)=_
    rw [h.keys,h.one,h.tape,h.index,wAdd,wAdd,wAdd,first,second]
  have ne (j k : ℕ) (hj : j<2^b) (hk : k<2^b) (h : j≠k) : word b j≠word b k :=
    fun eq => h ((word_exact hj).symm.trans ((congrArg Fin.val eq).trans (word_exact hk)))
  have inc (k : ℕ) : Bin.eval .add (Bin.eval .add (word b k) (s.reg 13)) (s.reg 13)=word b (k+2) :=
    by rw [h.one,wAdd,wAdd]
  refine ⟨⟨⟨h.one,h.zero,h.high,h.shift,h.mask,h.radixWord⟩,h.priceBase,h.stride,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_⟩,?_⟩
  · change Bin.eval .add (s.reg 30) (s.reg 13)=_;rw [h.scan,h.one,wAdd]
  · change Bin.eval .sub (s.reg 31) (s.reg 13)=_;rw [h.rest,h.one,dec cnt]
  · change Bin.eval .add (Bin.eval .add (s.reg 35) (s.reg 13)) (s.reg 13)=_;rw [h.index,inc]
  · change Bin.eval .add (Bin.eval .add (s.reg 36) (s.reg 13)) (s.reg 13)=_;rw [h.tape,inc]
  · change Bin.eval .add (Bin.eval .add (s.reg 37) (s.reg 13)) (s.reg 13)=_;rw [h.keys,inc]
  · rw [mem,ite_eq_right (ne _ _ (by omega) (by omega) (by omega)),
      ite_eq_right (ne _ _ (by omega) (by omega) (by omega)),
      ite_eq_right (ne _ _ (by omega) (by omega) (by omega)),ite_eq_left rfl]
  · rw [mem,ite_eq_right (ne _ _ (by omega) (by omega) (by omega)),
      ite_eq_right (ne _ _ (by omega) (by omega) (by omega)),ite_eq_left rfl]
  · rw [mem,ite_eq_right (ne _ _ (by omega) (by omega) (by omega)),ite_eq_left rfl]
  · rw [mem,ite_eq_left rfl]
  · intro z hl hh
    have diff (j : ℕ) (hj : j<2^b) (he : z.val≠j) : z≠word b j := by
      intro eq;rw [eq,word_exact hj] at he;contradiction
    rw [mem,ite_eq_right (diff _ (by omega) (by omega)),
      ite_eq_right (diff _ (by omega) (by omega)),ite_eq_right (diff _ (by omega) (by omega)),
      ite_eq_right (diff _ (by omega) (by omega))]

end WMI.PivotCache.Rebase.Register.Preflight.Pairs
