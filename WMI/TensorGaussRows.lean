import WMI.TensorGaussSweep

/-! One fixed loop over the full augmented rows, with a real in-memory
normalized pivot buffer shared by all scalar updates. -/
namespace WMI.TensorPrune.GaussRows
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
variable {F : Type} [Field F] {b q d : ℕ} {s : State b}

def next : List Op := [.alu .add 125 125 127,.alu .add 128 128 133,.alu .sub 130 130 133]
def step (q : ℕ) : Cmd := .seq (GaussSweep.operate q) (block next)
def code (q : ℕ) : Cmd := .loop 130 (step q)

def Model {d : ℕ} (p : Fin d) (V : Fin d → F) : ℕ → List (Fin d → F) → List (Fin d → F)
  | _, [] => []
  | i, X::xs => GaussSweep.transformed i p.val p X V :: Model p V (i+1) xs

def Image (e : F ≃ Fin q) (s : State b) {d : ℕ} :
    ℕ → List (Fin d → F) → Prop
  | _, [] => True
  | row, x::xs => Cells e s row (List.ofFn x) ∧ Image e s (row+d) xs

def disjoint (a n b m : ℕ) : Prop := a+n≤b ∨ b+m≤a

structure Room (b q d row tmp m mul sub : ℕ) : Prop where
  rowFit : row+m*d≤2^b
  tmpFit : tmp+d≤2^b
  timesFit : mul+q*q≤2^b
  minusFit : sub+q*q≤2^b
  width : d<2^b
  alphabet : q<2^b
  one : 1<2^b
  tmpApart : disjoint row (m*d) tmp d
  timesApart : disjoint row (m*d) mul (q*q)
  minusApart : disjoint row (m*d) sub (q*q)

omit [Field F] in
theorem Image.frame {e : F ≃ Fin q} {u : State b} {row a k : ℕ} {xs : List (Fin d → F)}
    (H : Image e s row xs) (fit : row+xs.length*d≤2^b) (D : disjoint row (xs.length*d) a k)
    (hf : Row.Frame s u a k) : Image e u row xs := by
  induction xs generalizing row with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.length_cons,Nat.succ_mul] at fit D
    unfold disjoint at D
    refine ⟨?_,ih H.2 (by omega) (by unfold disjoint;omega)⟩
    apply ElimRAM.cells_frame e _ H.1
    intro j hj
    rw [List.length_ofFn] at hj
    apply hf
    rw [word_exact (by omega)]
    omega

theorem operate_saves (q : ℕ) {r : Reg}
    (hr : r.val ≤ 133 ∨ 180 < r.val) :
    Rows.saves r (GaussSweep.operate q) = true := by
  have hn (w : Reg) (hw : 134≤w.val ∧ w.val≤180) : r ≠ w := by
    intro eq
    rw [eq] at hr
    omega
  simp [GaussSweep.operate,GaussSweep.probe,GaussSweep.cp,GaussSweep.rp,
    GaussSweep.copyPrep,GaussSweep.reducePrep,GaussReduce.code,GaussReduce.prep,
    WMI.PivotCache.StrideCopy.code,WMI.PivotCache.StrideCopy.body,ElimRAM.code,ElimRAM.body,
    block,Rows.saves,Rows.silent,
    hn 134 (by decide),hn 140 (by decide),hn 141 (by decide),hn 142 (by decide),
    hn 143 (by decide),hn 144 (by decide),hn 145 (by decide),hn 155 (by decide),
    hn 156 (by decide),hn 157 (by decide),hn 158 (by decide),hn 159 (by decide),
    hn 170 (by decide),hn 171 (by decide),hn 172 (by decide),hn 173 (by decide),
    hn 174 (by decide),hn 175 (by decide),hn 176 (by decide),hn 177 (by decide),
    hn 178 (by decide),hn 179 (by decide),hn 180 (by decide)]

theorem sweep {row tmp i times minus : ℕ} (e : F ≃ Fin q)
    (p : Fin d) (V : Fin d → F) (xs : List (Fin d → F))
    (A : GaussSweep.Args s row tmp d i p.val times minus)
    (hn : s.reg 130=word b xs.length) (hi : i+xs.length<2^b)
    (R : Room b q d row tmp xs.length times minus) (H : Image e s row xs)
    (hV : Cells e s tmp (List.ofFn V))
    (hM : Table e (·*·) s times) (hS : Table e (·-·) s minus) :
    ∃ t k, Exec (code q) s k t ∧ k≤(17*d+22)*xs.length+1 ∧
      Image e t row (Model p V i xs) ∧ Row.Frame s t row (xs.length*d) := by
  induction xs generalizing s i row with
  | nil => exact ⟨s,1,.stop hn,by simp,trivial,fun _ _ => rfl⟩
  | cons X xs ih =>
    have rFit := R.rowFit
    have dP := R.tmpApart
    have dM := R.timesApart
    have dS := R.minusApart
    simp only [List.length_cons,Nat.succ_mul] at rFit dP dM dS
    unfold disjoint at dP dM dS
    have R' : ElimRAM.Room b q row tmp d times minus := ⟨by omega,R.tmpFit,R.timesFit,
      R.minusFit,R.width,R.alphabet,R.one,by omega,by omega,by omega⟩
    obtain ⟨u,k,he,hk,hf,hX⟩ := GaussSweep.row_exec e p X V A R' (by simp at hi;omega) H.1 hV hM hS
    have ur (r : Reg) (hr : 125≤r.val ∧ r.val≤133) : u.reg r=s.reg r :=
      Rows.saved he r (operate_saves q (.inl hr.2))
    let v := execute next u
    have u125 : u.reg 125=word b row := (ur _ (by decide)).trans A.row
    have u127 : u.reg 127=word b d := (ur _ (by decide)).trans A.length
    have u128 : u.reg 128=word b i := (ur _ (by decide)).trans A.index
    have u130 : u.reg 130=word b (xs.length+1) := (ur _ (by decide)).trans hn
    have u133 : u.reg 133=word b 1 := (ur _ (by decide)).trans A.one
    have ha : GaussSweep.Args v (row+d) tmp d (i+1) p.val times minus := by
      refine ⟨?_,(ur _ (by decide)).trans A.temp,u127,?_,
        (ur _ (by decide)).trans A.pivot,(ur _ (by decide)).trans A.times,
        (ur _ (by decide)).trans A.minus,u133⟩
      · change Bin.eval .add (u.reg 125) (u.reg 127)=_
        rw [u125,u127,wAdd]
      · change Bin.eval .add (u.reg 128) (u.reg 133)=_
        rw [u128,u133,wAdd]
    have hnfit : xs.length+1<2^b := by simp at hi;omega
    have hb : v.reg 130=word b xs.length := by
      change Bin.eval .sub (u.reg 130) (u.reg 133)=_
      rw [u130,u133,wSub hnfit (by omega : 1≤xs.length+1)]
      rfl
    have vg : v.mem=u.mem := rfl
    have hframe : Row.Frame s v row d := fun a ha => (congrFun vg a).trans (hf a ha)
    have Rv : Room b q d (row+d) tmp xs.length times minus :=
      ⟨by omega,R.tmpFit,R.timesFit,R.minusFit,R.width,R.alphabet,R.one,
        by unfold disjoint;omega,by unfold disjoint;omega,by unfold disjoint;omega⟩
    have Hv : Image e v (row+d) xs :=
      H.2.frame (by omega) (Or.inr (Nat.le_refl _)) hframe
    have Vv : Cells e v tmp (List.ofFn V) :=
      ElimRAM.cells_frame e (by
        intro j hj
        rw [List.length_ofFn] at hj
        apply hframe
        have hh := R.tmpFit
        rw [word_exact (by omega)]
        omega) hV
    have Mv := ElimRAM.preserves_table e (·*·) R.timesFit (by omega) hframe hM
    have Sv := ElimRAM.preserves_table e (·-·) R.minusFit (by omega) hframe hS
    obtain ⟨t,k',ht,hk',hT,hFt⟩ := ih ha hb (by simp at hi;omega) Rv Hv Vv Mv Sv
    refine ⟨t,_,.more (hn ▸ wNonzero hnfit (Nat.zero_lt_succ _))
      (.seq he (block_exec _ _)) ht,?_,?_,?_⟩
    · have : next.length=3 := rfl
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · refine ⟨?_,hT⟩
      apply ElimRAM.cells_frame e _ (Cells.congr vg.symm hX)
      intro j hj
      rw [List.length_ofFn] at hj
      apply hFt
      rw [word_exact (by omega)]
      omega
    · intro a ha
      simp only [List.length_cons,Nat.succ_mul] at ha
      exact (hFt _ (by omega)).trans (hframe _ (by omega))

end WMI.TensorPrune.GaussRows
