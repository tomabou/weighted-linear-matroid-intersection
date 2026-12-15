import WMI.TensorGaussReduce
import WMI.TensorSelectCopy
import WMI.TensorGaussStep

/-! One physical row of a Gauss–Jordan pass. The diagonal row is copied
from normalized scratch; the other rows use the current pivot symbol as
their coefficient and the same scratch vector. -/
namespace WMI.TensorPrune.GaussSweep
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.PivotCache.StrideCopy
variable {F : Type} [Field F] {b q d : ℕ} {s : State b}

def probe : Op := .alu .eq 134 128 129
def copyPrep : List Op := [.mov 155 126,.mov 156 125,.mov 157 133,.mov 158 127]
def reducePrep : List Op := [.mov 140 125,.mov 141 126,.mov 142 127,.mov 143 129,.mov 144 131,.mov 145 132]
def cp : Cmd := .seq (block copyPrep) WMI.PivotCache.StrideCopy.code
def rp (q : ℕ) : Cmd := .seq (block reducePrep) (GaussReduce.code q)
def operate (q : ℕ) : Cmd := .seq (.op probe) (.branch 134 cp (rp q))

structure Args (s : State b) (row temp d i p times minus : ℕ) : Prop where
  row : s.reg 125=word b row
  temp : s.reg 126=word b temp
  length : s.reg 127=word b d
  index : s.reg 128=word b i
  pivot : s.reg 129=word b p
  times : s.reg 131=word b times
  minus : s.reg 132=word b minus
  one : s.reg 133=word b 1

def transformed (i p : ℕ) (j : Fin d) (X V : Fin d → F) : Fin d → F :=
  if i=p then V else fun c => X c-X j*V c

private theorem zipFn {A B C : Type} {n : ℕ}
    (f : A → B → C) (X : Fin n → A) (Y : Fin n → B) :
    List.zipWith f (List.ofFn X) (List.ofFn Y) = List.ofFn (fun j => f (X j) (Y j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons,ih]
    
theorem row_exec (e : F ≃ Fin q) {row temp i times minus : ℕ}
    (j : Fin d) (X V : Fin d → F)
    (A : Args s row temp d i j.val times minus)
    (R : ElimRAM.Room b q row temp d times minus) (hi : i<2^b)
    (hX : Cells e s row (List.ofFn X)) (hV : Cells e s temp (List.ofFn V))
    (hM : Table e (·*·) s times) (hS : Table e (·-·) s minus) :
    ∃ t k, Exec (operate q) s k t ∧ k≤17*d+17 ∧ Row.Frame s t row d ∧
      Cells e t row (List.ofFn (transformed i j.val j X V)) := by
  let u := probe.exec s
  have hu : u.mem=s.mem := rfl
  have hj : j.val<2^b := j.isLt.trans R.countFit
  have g : u.reg 134 = word b (if i=j.val then 1 else 0) := by
    change Bin.eval .eq (s.reg 128) (s.reg 129)=_
    rw [A.index,A.pivot,Bin.eval,word_exact hi,word_exact hj]
  by_cases h : i=j.val
  · let v := execute copyPrep u
    have hC : Ready v temp row d := ⟨A.temp,A.row,A.one,A.length⟩
    have hM' : v.mem=s.mem := rfl
    obtain ⟨t,he,hf,hT,_⟩ := SelectCopy.prep e V hC R.pFit R.xFit R.countFit
      (by have := R.apartP; omega) (Cells.congr hM'.symm hV)
    have hg : u.reg 134 ≠ word b 0 := by
      rw [g,ite_eq_left h]
      exact wNonzero R.oneFit (by decide)
    refine ⟨t,_,.seq .op (.yes hg (.seq (block_exec _ _) he)),?_,hf,?_⟩
    · have : copyPrep.length=4 := rfl
      omega
    · simpa only [transformed,h,ite_true] using hT
  · let v := execute reducePrep u
    have hM' : v.mem=s.mem := rfl
    let j' : Fin (List.ofFn X).length := ⟨j.val,by simp⟩
    obtain ⟨t,he,hf,hout⟩ := GaussReduce.exec e (List.ofFn X) (List.ofFn V) j'
      List.length_ofFn List.length_ofFn A.row A.temp A.length A.pivot A.times A.minus
      (by intro a b; rw [hM']; exact hM a b) (by intro a b; rw [hM']; exact hS a b)
      R (Cells.congr hM'.symm hX) (Cells.congr hM'.symm hV)
    have hg : u.reg 134 = word b 0 := by rw [g,ite_eq_right h]
    refine ⟨t,_,.seq .op (.no hg (.seq (block_exec _ _) he)),?_,hf,?_⟩
    · have : reducePrep.length=6 := rfl
      omega
    · change Cells e t row (List.zipWith (fun a v => a-((List.ofFn X).get j')*v)
        (List.ofFn X) (List.ofFn V)) at hout
      simpa [transformed,h,j',zipFn] using hout

end WMI.TensorPrune.GaussSweep
