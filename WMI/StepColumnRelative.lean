import WMI.StepColumnRank
import WMI.StepPriorityColumns
import WMI.PivotIndexIota

/-! # Native relative order from two true physical maps

The source is the old permanent-tag→slot tape. The first index list is the
new slot→permanent-tag tape. At the end the caller may overwrite that old
inverse table, since the independent relative tape retains the composition.
-/
namespace WMI.StepTranspose.ColumnRelative
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache

variable {b m p u n : ℕ} {s : State b}
variable {old new : Fin n ≃ Fin n}

def perm (old new : Fin n ≃ Fin n) := new.trans old.symm

def indices (new : Fin n ≃ Fin n) := PriorityRows.ids new

def setup : List Op :=
  [.lit 185 1,.lit 186 1,.lit 205 1,.mov 207 243,.mov 208 244,.mov 206 245,.mov 209 241]

def code : Cmd := .seq (block setup) IndexCopy.line

def ticks (n : ℕ) := 8+18*n

structure Args (s : State b) (m p u n : ℕ) : Prop where
  inverse : s.reg 243=word b m
  forward : s.reg 244=word b p
  output : s.reg 245=word b u
  count : s.reg 241=word b n

structure Room (b m p u n : ℕ) : Prop where
  old : m+n≤u
  forward : p+n≤u
  finish : u+n≤2^b
  count : n<2^b
  word : 1<2^b

theorem indices_native (I : Position.Forward s p new) : IndexCopy.Index s p n (indices new) := by
  intro j hj
  rw [I ⟨j,hj⟩]
  simp [indices,PriorityRows.ids,hj]

theorem exec (A : Args s m p u n) (R : Room b m p u n)
    (O : Position.Image s m old) (N : Position.Forward s p new) :
    ∃ t, Exec code s (ticks n) t ∧ Position.Forward t u (perm old new) ∧
      IndexCopy.Index t u n (PriorityRows.ids (perm old new)) ∧ Gather.Outside s t u n := by
  let v := execute setup s
  have r : IndexCopy.LineRoom b 1 m p 1 u n (indices new) := by
    refine ⟨R.word,R.count,by simpa only [Nat.mul_one] using R.finish,R.forward,?_⟩
    intro j hj
    simp only [indices,PriorityRows.ids,dite_eq_left hj,Nat.mul_one]
    exact (Nat.add_le_add_left (Nat.succ_le_of_lt (new ⟨j,hj⟩).isLt) m).trans R.old
  obtain ⟨t,step,_,fr,out⟩ := IndexCopy.line_exec
    (s:=v) ⟨rfl,rfl,A.inverse,A.forward,A.count,rfl,A.output⟩ r (indices_native N)
  have I : Position.Forward t u (perm old new) := by
    intro j
    have h := out j.val j.isLt 0 (by decide)
    change t.mem (word b (u+j.val*1+0))=s.mem (word b (m+indices new j.val*1+0)) at h
    simp only [Nat.mul_one,Nat.add_zero,indices,PriorityRows.ids,dite_eq_left j.isLt] at h
    exact h.trans (O.inverse (new j))
  refine ⟨t,?_,I,indices_native I,fun x hx => fr x (by simpa only [Nat.mul_one] using hx)⟩
  rw [show ticks n=setup.length+IndexCopy.lineCost 1 n by simp [ticks,setup,IndexCopy.lineCost];omega]
  exact .seq (block_exec _ _) step

end WMI.StepTranspose.ColumnRelative
