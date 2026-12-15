import WMI.SearchBandTapes
import WMI.PivotPermuteIndex
import WMI.CostReducedInitClear

/-!
# Fixed-register routines for the physical projection

Each axis is read once; positions may be sparse and nonconsecutive.
The destination range may contain arbitrary previous contents.
-/
namespace WMI.Search.Build.Band.Machine
open WMI.RAM WMI.Packed WMI.Search.Nested WMI.Search.Nested.Dispatch WMI.PivotCache WMI.PivotCache.Seed

variable {b p q d h a k l n r g u v w i j : ℕ} {s t : State b}
variable {X : Fin n → Fin w} {Y : Fin n ≃ Fin n}
variable {r₀ r₁ r₂ r₃ : Reg}

def keep (z : Reg) := z.val≤92 ∨ (135≤z.val ∧ z.val<150) ∨
  (153<z.val ∧ z.val<185) ∨ 210<z.val

theorem keep_shield (z : Reg) (h : Trials.shield z) : keep z := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold keep <;> decide

structure Wrote (d e : ℕ) (s t : State b) : Prop where
  pins : ∀ z : Reg, keep z → t.reg z=s.reg z
  mem : ∀ z : Word b, z.val<d ∨ e≤z.val → t.mem z=s.mem z

def bind_inverse (src dst count : Reg) : List Op :=
  [.mov 95 src,.mov 99 dst,.mov 97 count]

def invert (src dst count : Reg) :=
  Cmd.seq (block (bind_inverse src dst count)) Position.init

theorem inversion (raw : Position.Image s p Y)
    (order : p+n≤d) (fit : d+n<2^b)
    (src : s.reg r₀=word b p) (dst : s.reg r₁=word b d)
    (count : s.reg r₂=word b n)
    (a₁ : 210<r₁.val) (a₂ : 210<r₂.val) :
    ∃ t, Exec (invert r₀ r₁ r₂) s (6+8*n) t ∧
      Position.Forward t d Y ∧ Wrote d (d+n) s t := by
  let x := execute (bind_inverse r₀ r₁ r₂) s
  have h₁ : r₁≠95 := by intro e;subst r₁;contradiction
  have h₂ : r₂≠95 := by intro e;subst r₂;contradiction
  have h₃ : r₂≠99 := by intro e;subst r₂;contradiction
  have arg : x.reg 95=word b p ∧ x.reg 99=word b d ∧ x.reg 97=word b n := by
    simp [x,bind_inverse,execute_cons,execute_nil,Op.exec,State.put,src,dst,count,h₁,h₂,h₃]
  have input : Position.Forward x p Y.symm := raw.inverse
  obtain ⟨t,go,tape,_,fr⟩ := Position.make_inverse arg.1 arg.2.1 arg.2.2
    ⟨by omega,by omega,.inl order,by omega⟩ input
  refine ⟨t,?_,tape.inverse,?_⟩
  · rw [show 6+8*n=(bind_inverse r₀ r₁ r₂).length+(3+8*n) by
      rw [show (bind_inverse r₀ r₁ r₂).length=3 by rfl];omega]
    exact .seq (block_exec _ _) go
  · constructor
    · intro z hz
      unfold keep at hz
      rw [Rows.saved go z (Position.init_saves z (by omega))]
      apply Rows.saved (block_exec _ _)
      have ne (y : Reg) (lo : 93≤y.val) (hi : y.val≤99) : z≠y :=
        fun eq => by subst z;omega
      simp [bind_inverse,block,Rows.saves,Rows.silent,ne 95 (by decide) (by decide),
        ne 97 (by decide) (by decide),ne 99 (by decide) (by decide)]
    · exact fr

theorem indexed (ids : ∀ i : Fin n, s.mem (word b (p+i.val))=word b (X i).val)
    (args : IndexCopy.Args s 1 a p 1 d n)
    (lo : p+n≤d) (lower : a+w≤d) (fit : d+n<2^b) (big : 1<b) :
    ∃ t, Exec IndexCopy.line s (1+18*n) t ∧
      (∀ i : Fin n, t.mem (word b (d+i.val))=s.mem (word b (a+(X i).val))) ∧
      Wrote d (d+n) s t := by
  let f (i : ℕ) := if h : i<n then (X ⟨i,h⟩).val else 0
  have image : IndexCopy.Index s p n f := by
    intro i hi
    rw [show f i=(X ⟨i,hi⟩).val from dite_eq_left hi]
    exact ids ⟨i,hi⟩
  have room : IndexCopy.LineRoom b 1 a p 1 d n f := by
    refine ⟨by have : b<2^b := Nat.lt_two_pow_self;omega,by omega,by omega,lo,?_⟩
    intro i hi
    rw [show f i=(X ⟨i,hi⟩).val from dite_eq_left hi]
    have := (X ⟨i,hi⟩).isLt;omega
  obtain ⟨t,go,_,fr,out⟩ := IndexCopy.line_exec args room image
  refine ⟨t,by rwa [show 1+18*n=IndexCopy.lineCost 1 n by unfold IndexCopy.lineCost;omega],?_,?_⟩
  · intro i
    have eq := out _ i.isLt 0 (by decide)
    simpa only [Nat.mul_one,Nat.add_zero,f,i.isLt,dite_true,Fin.eta] using eq
  · constructor
    · intro z hz
      unfold keep at hz
      have ne (y : Reg) (l₁ : 205≤y.val) (l₂ : y.val≤210) : z≠y :=
        fun e => by subst z;omega
      exact Rows.saved go z (IndexCopy.saves _ (by omega) (ne 206 (by decide) (by decide))
        (ne 208 (by decide) (by decide)) (ne 209 (by decide) (by decide))
        (ne 210 (by decide) (by decide)))
    · simpa only [WMI.PivotCache.Gather.Outside,Nat.mul_one] using fr

end WMI.Search.Build.Band.Machine
