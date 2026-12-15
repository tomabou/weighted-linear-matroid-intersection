import WMI.CostReducedBankLease
import WMI.TwinDualPlace
import WMI.CostReducedBankAtlas

/-! Native identity column-position tape for the initial packed GX epoch.
Every tag is written; no part of the tape is assumed zero initially. -/
namespace WMI.Cost.WideOuter.Reduced.IdMap
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.PivotCache
open WMI.PivotCache.TwinDual.PlaceFixed
variable {s t z : State b} {r k m p i rem : ℕ} {x : Bool}

def row : List Op :=
  [.store 95 96,.alu .add 95 95 98,.alu .add 96 96 98,.alu .sub 97 97 98]
def walk : Cmd := .loop 97 (block row)
def mapFrom (x : Bool) : List Op :=
  [.lit 98 1,.lit 96 0,.mov 97 91,.lit 95 4,.alu .add 95 90 95,
    .lit 99 (if x then 25 else 0),.alu .add 95 95 99] ++
    (if x then [.alu .add 95 95 91] else [])
def init (x : Bool) : Cmd := .seq (.seq (block Seed.start)
  (.seq (block (Bank.position 8)) (block (mapFrom x)))) walk

structure Cursor (s : State b) (p m i : ℕ) : Prop where
  ptr : s.reg 95=word b (p+i)
  index : s.reg 96=word b i
  count : s.reg 97=word b (m-i)
  one : s.reg 98=word b 1

structure Partial (s t : State b) (p m i : ℕ) : Prop where
  past : ∀ j < i, t.mem (word b (p+j))=word b j
  frame : Load.Outside s t p m

theorem scan (A : Cursor s p m i) (M : Partial z s p m i) (sum : i+rem=m)
    (endFit : p+m≤2^b) (countFit : m<2^b) :
    ∃ t, Exec walk s (6*rem+1) t ∧ Position.Image t p (Equiv.refl (Fin m)) ∧
      Load.Outside z t p m := by
  induction rem generalizing i s with
  | zero =>
    have E : i=m := by omega
    subst i
    exact ⟨s,.stop (by rw [A.count,Nat.sub_self]),⟨endFit,fun j => M.past j.val j.isLt⟩,M.frame⟩
  | succ rem ih =>
    let w := execute row s
    have mem : w.mem = (s.write (word b (p+i)) (word b i)).mem := by
      change (s.write (s.reg 95) (s.reg 96)).mem=_
      rw [A.ptr,A.index]
    have N : Cursor w p m (i+1) := by
      refine ⟨?_,?_,?_,A.one⟩
      · change Bin.eval .add (s.reg 95) (s.reg 98)=_
        rw [A.ptr,A.one,wAdd,Nat.add_assoc]
      · change Bin.eval .add (s.reg 96) (s.reg 98)=_
        rw [A.index,A.one,wAdd]
      · change Bin.eval .sub (s.reg 97) (s.reg 98)=_
        rw [A.count,A.one,wSub (by omega) (by omega),Nat.sub_sub]
    have loc : p+i<2^b := by omega
    have R : Partial z w p m (i+1) := by
      refine ⟨?_,?_⟩
      · intro j hj
        by_cases E : j=i
        · subst j;rw [mem,State.write_eq]
        · have ne : word b (p+j)≠word b (p+i) := by
            intro H
            have M := congrArg Fin.val H
            rw [word_exact (by omega),word_exact loc] at M
            omega
          rw [mem,State.write_ne _ _ ne]
          exact M.past j (by omega)
      · intro a h
        rw [mem,State.write_ne _ _ (by intro E;rw [E,word_exact loc] at h;omega)]
        exact M.frame a h
    obtain ⟨t,E,T,F⟩ := ih N R (by omega)
    have ne : s.reg 97≠word b 0 := by rw [A.count];exact wNonzero (by omega) (by omega)
    refine ⟨t,?_,T,F⟩
    rw [show 6*(rem+1)+1=1+row.length+1+(6*rem+1) by unfold row;simp;omega]
    exact .more ne (block_exec _ _) E

theorem ready (h₀ : s.mem (word b 0)=word b r) (h₁ : s.mem (word b 1)=word b k) :
    ∃ t, Exec (.seq (block Seed.start) (.seq (block (Bank.position 8)) (block (mapFrom x))))
      s (24+(14+(if x then 8 else 7))) t ∧ t.mem=s.mem ∧ Cursor t (lowMap r k x) (Seed.cols r k) 0 := by
  let a := execute Seed.start s
  let v := execute (Bank.position 8) a
  let t := execute (mapFrom x) v
  have C := seed_cursor h₀ h₁
  obtain ⟨B,M,S⟩ := Bank.position_exec 8 (show Bank.Header a k from h₁)
  have count : v.reg 91=word b (Seed.cols r k) :=
    (S _ (by decide) (by decide) (by decide) (by decide)).trans C.width
  have loc : v.reg 90=word b (lowKeys k) := B.2
  refine ⟨t,.seq (block_exec _ _) (.seq (block_exec _ _) ?_),?_,?_,?_,?_,?_⟩
  · cases x <;> exact block_exec _ _
  · have eq : t.mem=v.mem := by cases x <;> rfl
    exact eq.trans M
  · cases x
    · unfold t mapFrom
      change Bin.eval .add (Bin.eval .add (v.reg 90) (word b 4)) (word b 0)=_
      rw [loc,wAdd,wAdd]
      simp [lowMap]
    · unfold t mapFrom
      change Bin.eval .add (Bin.eval .add (Bin.eval .add (v.reg 90) (word b 4)) (word b 25))
        (v.reg 91)=_
      rw [loc,count,wAdd,wAdd,wAdd]
      unfold lowMap;simp only [ite_true,Nat.add_zero]
      congr 1;omega
  · cases x <;> rfl
  · rw [Nat.sub_zero]
    cases x <;> exact count
  · cases x <;> rfl

theorem execute (h₀ : s.mem (word b 0)=word b r) (h₁ : s.mem (word b 1)=word b k)
    (fit : lowMap r k x+Seed.cols r k≤2^b) (C : Seed.cols r k<2^b) :
    ∃ t n, Exec (init x) s n t ∧ n≤47+6*Seed.cols r k ∧
      Position.Image t (lowMap r k x) (Equiv.refl (Fin (Seed.cols r k))) ∧
      Load.Outside s t (lowMap r k x) (Seed.cols r k) := by
  obtain ⟨v,E,K,A⟩ := ready (x:=x) h₀ h₁
  obtain ⟨t,D,M,F⟩ := scan A ⟨fun _ l => False.elim (Nat.not_lt_zero _ l),fun a _=>congrFun K a⟩
    (Nat.zero_add _) fit C
  refine ⟨t,(24+(14+(if x then 8 else 7)))+(6*Seed.cols r k+1),?_,?_,M,F⟩
  · exact .seq E D
  · cases x <;> simp <;> omega

end WMI.Cost.WideOuter.Reduced.IdMap
