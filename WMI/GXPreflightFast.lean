import WMI.GXPreflightIssue
import WMI.GXDictRadixDistinct
import WMI.PackedWalk

/-! # Exact b-bit dictionary with no quadratic insertion pass
Input records are read via live forward labels. The high-price
quotient keys are not assumed small in the local rank. -/
namespace WMI.PivotCache.Rebase.Register.Preflight.Pairs
open WMI.RAM WMI.Packed.Walk
open WMI.GX.Net.Physical.Book.Link.Rank (dec)
open WMI.GX.Net.Physical.Book.Link WMI.GX.Net.Physical.Book.Link.Build

variable {b r a i n p q d f j : ℕ} {s t : State b} {side : Bool}
  {x : ℤ} {ys : List ℤ}



set_option maxHeartbeats 1500000
variable {z : Fin r → ℤ}

theorem Built.pair (A : Built s r 0 p q (List.ofFn z)) (j : Fin (2*r)) :
    s.mem (word b (p+j.val))=word b j.val ∧
    s.mem (word b (q+j.val))=word b (Dedup.biased b z j) := by
  let i : Fin r := ⟨j.val/2,by have := j.isLt;omega⟩
  have H := A i.val (z i) (by
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn])
  simp only [Nat.zero_add] at H
  change _ ∧ _=word b (if j.val%2=0 then Build.code b r (z i) else bias b r (quotient r (z i)-1))
  by_cases e : j.val%2=0
  · rw [ite_eq_left e]
    have same : j.val=2*i.val := by unfold i;dsimp;omega
    rw [same];exact ⟨H.ix,H.val⟩
  · rw [ite_eq_right e]
    have same : j.val=2*i.val+1 := by unfold i;dsimp;omega
    rw [same,←Nat.add_assoc,←Nat.add_assoc];exact ⟨H.ix',H.val'⟩

def align : List Op :=
  [.mov 30 132,.alu .add 31 135 131,.mov 32 131,.mov 33 135,.mov 141 225]

def fast (side : Bool) := Cmd.seq (gather side)
  (.seq Binary.all (.seq (block align) Dedup.command))

def fee (r b : ℕ) := gatherFee r + (Binary.bill (2*r) b + (5+(30*r+5)))

theorem in_tape (P : Cost.Radix.Layout) (b : ℕ) :
    (P.after b).src=P.src ∨ (P.after b).src=P.dst := by
  induction b generalizing P with
  | zero => exact Or.inl rfl
  | succ b ih => exact (ih P.swap).symm

theorem fast_exec (I : Input s p r f a)
    (ag : Agenda s p r f a side (List.ofFn z)) (hb : bits r<b)
    (paid : ∀ j, Clean b r (z j)) (fit : output p r+2*r<2^b) :
    ∃ t k xs, Exec (fast side) s k t ∧ k≤fee r b ∧
      Constants t r ∧ t.reg 37=word b xs.length ∧
      Words t (output p r) xs ∧ Exact b z xs ∧ Frame s t p (8*r+2) ∧ t.reg 141=s.reg 141 := by
  have big : 1<b := by unfold bits at hb;omega
  obtain ⟨v,k,e,hk,L,G,F,C,saved⟩ := gather_exec I ag hb (by omega)
  let P := region p r
  have room : Cost.Radix.Room P b (2*r) 2 := by
    unfold P region;unfold output at fit
    constructor <;> (try dsimp only) <;> omega
  let value (j : Fin (2*r)) := word b (Dedup.biased b z j)
  obtain ⟨u,y,E,S,D,K,sorted,bij,fr⟩ :=
    Binary.sort (key:=value) L.ready L.width L.lim room big (fun j => (G.pair j).1) (fun j => (G.pair j).2)
  let o := Equiv.ofBijective y bij
  let v' := execute align u
  have A : Dedup.Args v' (P.after b).src (output p r) (p+4*r+2) (2*r) := by
    have count : v'.reg 32=word b (2*r) :=
      (Cost.Radix.preserved E (j:=131) (by decide)).trans L.ready.rows
    have key : v'.reg 33=word b (p+4*r+2) :=
      (Cost.Radix.preserved E (j:=135) (by decide)).trans L.ready.keys
    refine ⟨S,?_,count,key⟩
    change Bin.eval .add (v'.reg 33) (v'.reg 32)=_
    rw [key,count,wAdd,output,show p+4*r+2+2*r=p+6*r+2 by omega]
  have low : (P.after b).src+2*r≤output p r := by
    rcases in_tape P b with h|h <;> rw [h] <;> simp only [P,region,output] <;> omega
  have mon : Monotone (Dedup.biased b z ∘ o) := by
    intro i j ij
    have H := sorted ij
    dsimp only [value] at H
    rw [word_exact (Dedup.biased_fit paid _),word_exact (Dedup.biased_fit paid _)] at H
    exact H
  obtain ⟨t,l,xs,endE,cost,N,W,X,M⟩ :=
    Dedup.from_sorted o mon paid A D K low (by unfold output;omega) big fit
  have keep (j : Reg) (small : j.val≤25) : t.reg j=v.reg j :=
    Rank.frame (.seq E (.seq (block_exec align u) endE)) (f:=fun x => decide (25<x.val))
      (by decide) j (by simp only [decide_eq_false_iff_not];omega)
  refine ⟨t,_,xs,.seq e (.seq E (.seq (block_exec _ _) endE)),?_,
    ⟨(keep _ (by decide)).trans C.one,(keep _ (by decide)).trans C.zero,
     (keep _ (by decide)).trans C.high,(keep _ (by decide)).trans C.shift,
     (keep _ (by decide)).trans C.mask,(keep _ (by decide)).trans C.radixWord⟩,N,W,X,?_,?_⟩
  · exact Nat.add_le_add hk (Nat.add_le_add_left (Nat.add_le_add_left cost 5) _)
  · intro x hx
    have := X.limit
    have h (z : ℕ) (hz : p≤z) (hq : z≤p+6*r+2) :
        x.val<z ∨ z+2*r≤x.val := by omega
    have a0 : t.mem x=u.mem x := M x (by unfold output;omega)
    exact a0.trans ((fr x (by unfold region;dsimp;omega)
      (h _ (le_refl _) (by unfold region;dsimp;omega))
      (h _ (Nat.le_add_right _ _) (by unfold region;dsimp;omega))).trans (F x (by omega) (by omega)))
  · rw [Cost.Radix.preserved endE (j:=141) (by decide)]
    exact (Cost.Radix.preserved E (j:=225) (by decide)).trans saved

end WMI.PivotCache.Rebase.Register.Preflight.Pairs
