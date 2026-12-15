import WMI.GXPreflightTape
import WMI.GXPreflightRadix
import WMI.PackedWalk

/-! # Stable indexed sort of high-price quotient words
Input records are read via live forward labels. The high-price
quotient keys are not assumed small in the local rank. -/
namespace WMI.PivotCache.Rebase.Register.Preflight.Pairs
open WMI.RAM WMI.Packed.Walk
open WMI.GX.Net.Physical.Book.Link.Rank (dec)
open WMI.GX.Net.Physical.Book.Link WMI.GX.Net.Physical.Book.Link.Build

variable {b r a i n p q d f j : ℕ} {s t : State b} {side : Bool}
  {x : ℤ} {ys : List ℤ}


def region (p r : ℕ) : Cost.Radix.Layout := ⟨p,p+2*r,p+4*r,p+4*r+2⟩
def output (p r : ℕ) := p+6*r+2

def init : List Op :=
  [.mov 225 141,.lit 130 2,.alu .add 131 31 31,.mov 132 10,
   .alu .add 133 132 131,.alu .add 134 133 131,.alu .add 135 134 130,
   .mov 136 14,.mov 137 13,.mov 138 13,.mov 139 14,.mov 190 13,.alu .sub 188 14 13,
   .mov 35 14,.mov 36 132,.mov 37 135]

def gather (side : Bool) := Cmd.seq (bootCode side) (.seq (block init) (loop side))
def gatherFee (r : ℕ) := setupFee r+(init.length+(23*r+1))

structure Launch (s : State b) (p r : ℕ) : Prop where
  ready : Cost.Radix.ABI s (region p r) (2*r) 2 0 1
  width : s.reg 190=word b 1
  lim : s.reg 188=word b (2^b-1)

theorem seed (V : Visiting s p r 0 f a r side) :
    let y := execute init s
    Point y r a f r 0 p (p+4*r+2) side ∧ Launch y p r := by
  intro y
  have count : y.reg 131=word b (2*r) := by
    change Bin.eval .add (s.reg 31) (s.reg 31)=_
    rw [V.rest,wAdd,two_mul]
  have dest : y.reg 133=word b (p+2*r) := by
    change Bin.eval .add (s.reg 10) (y.reg 131)=_
    rw [V.base,count,wAdd]
  have endIx : y.reg 134=word b (p+4*r) := by
    change Bin.eval .add (y.reg 133) (y.reg 131)=_
    rw [dest,count,wAdd,show p+2*r+2*r=p+4*r by omega]
  have key : y.reg 135=word b (p+4*r+2) := by
    change Bin.eval .add (y.reg 134) (word b 2)=_
    rw [endIx,wAdd]
  refine ⟨⟨⟨V.one,V.zero,V.high,V.shift,V.mask,V.radixWord⟩,V.priceBase,V.stride,V.ptr,V.rest,V.zero,V.base,key⟩,
    ⟨⟨rfl,count,V.base,dest,endIx,key,V.zero,V.one,V.one,V.zero⟩,V.one,?_⟩⟩
  change Bin.eval .sub (s.reg 14) (s.reg 13)=_
  rw [V.zero,V.one,Bin.eval,word_val,Nat.zero_mod,Nat.zero_add]
  have h : 1≤2^b := Nat.two_pow_pos b
  by_cases k : 1<2^b
  · rw [word_exact k]
  · have eq : b=0 := by by_contra he; have : b<2^b := Nat.lt_two_pow_self;omega
    subst b;decide

theorem gather_exec {z : Fin r → ℤ} (I : Input s p r f a)
    (ag : Agenda s p r f a side (List.ofFn z)) (hb : bits r<b)
    (fit : output p r<2^b) :
    ∃ t k, Exec (gather side) s k t ∧ k≤gatherFee r ∧ Launch t p r ∧
      Built t r 0 p (p+4*r+2) (List.ofFn z) ∧ Aside s t p (p+4*r+2) (2*r) ∧
      Constants t r ∧ t.reg 225=s.reg 141 := by
  obtain ⟨v,e,h,mem⟩ := initialExec I side hb
  obtain ⟨A,B⟩ := seed h
  let w := execute init v
  have J : Agenda w p r f a side (List.ofFn z) := by
    unfold Agenda atPrice at ag ⊢
    rw [show w.mem=s.mem from mem]
    exact ag
  have pt : Point w r a f (List.ofFn z).length 0 p (p+4*r+2) side := by
    rw [List.length_ofFn];exact A
  unfold output at fit
  obtain ⟨t,k,E,K,X,F⟩ := prep pt J le_rfl
    (by rw [List.length_ofFn];omega) (by rw [List.length_ofFn];omega)
  rw [List.length_ofFn] at K F
  have reg (j : Reg) (larger : 38≤j.val) : t.reg j=w.reg j :=
    Rank.frame E (f:=fun j => decide (j.val<38)) (by cases side <;> decide) _
      (by simp only [decide_eq_false_iff_not];omega)
  have keep (j : Reg) (hj : j.val≤25) : t.reg j=w.reg j :=
    Rank.frame E (f:=fun j => decide (25<j.val)) (by cases side <;> decide) _
      (by simp only [decide_eq_false_iff_not];omega)
  refine ⟨t,_,.seq e (.seq (block_exec _ _) E),by unfold gatherFee;omega,
    ⟨⟨(reg _ (by decide)).trans B.ready.radix,(reg _ (by decide)).trans B.ready.rows,
       (reg _ (by decide)).trans B.ready.src,(reg _ (by decide)).trans B.ready.dst,
       (reg _ (by decide)).trans B.ready.count,(reg _ (by decide)).trans B.ready.keys,
       (reg _ (by decide)).trans B.ready.shift,(reg _ (by decide)).trans B.ready.mask,
       (reg _ (by decide)).trans B.ready.one,(reg _ (by decide)).trans B.ready.zero⟩,
       (reg _ (by decide)).trans B.width,(reg _ (by decide)).trans B.lim⟩,
    X,fun x h k => (F x h k).trans (congrFun mem x),
    ⟨(keep _ (by decide)).trans h.one,(keep _ (by decide)).trans h.zero,
     (keep _ (by decide)).trans h.high,(keep _ (by decide)).trans h.shift,
     (keep _ (by decide)).trans h.mask,(keep _ (by decide)).trans h.radixWord⟩,?_⟩
  rw [reg _ (by decide)]
  exact Cost.Radix.preserved e (j:=141) (by cases side <;> decide)

end WMI.PivotCache.Rebase.Register.Preflight.Pairs
