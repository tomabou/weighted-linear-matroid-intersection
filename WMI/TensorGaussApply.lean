import WMI.TensorGaussControl

/-! Given the already exchanged matrix, normalize its actual diagonal
row to scratch, then run the same in-place program on all augmented rows. -/
namespace WMI.TensorPrune.GaussControl
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Gauss (Square)
open WMI.TensorPrune.GaussImage
variable {F : Type} [Field F] {b q n : ℕ} {s t : State b}

structure Room (b q n base tmp mul sub inv : ℕ) : Prop where
  width : 2*n<2^b
  tmpFit : tmp+2*n≤2^b
  tmpGap : base+n*(2*n)≤tmp
  mulGap : mul+q*q≤base
  subGap : sub+q*q≤base
  invGap : inv+q≤base
  field : q<2^b
  one : 1<2^b

def Frame (s t : State b) (base size tmp width : ℕ) :=
  ∀ a : Word b, (a.val<base ∨ base+size≤a.val) →
    (a.val<tmp ∨ tmp+width≤a.val) → t.mem a=s.mem a

def applyCode (q : ℕ) : Cmd := .seq (normPart q) (sweepPart q)

theorem apply_exec (e : F ≃ Fin q) {base tmp mul sub inv rem : ℕ} {A B : Square F n}
    (p : Fin n) (S : Args s base n p.val rem tmp mul sub inv)
    (hp : s.reg 110=word b (base+p.val*(2*n))) (H : Holds e s base A B)
    (R : Room b q n base tmp mul sub inv)
    (hM : Table e (·*·) s mul) (hS : Table e (·-·) s sub)
    (hI : WMI.PivotCache.Append.Inverses e s inv) :
    ∃ t k, Exec (applyCode q) s k t ∧ k≤(34*n+44)*n+26 ∧
      Holds e t base (Gauss.step A A p) (Gauss.step A B p) ∧ stable s t ∧
      Frame s t base (n*(2*n)) tmp (2*n) := by
  let X := List.ofFn (blockVal A B p)
  let u := execute normPrep s
  have h148 : u.reg 148=word b (base+p.val*(2*n)+p.val) := by
    change Bin.eval .add (s.reg 110) (s.reg 103)=_
    rw [hp,S.index,wAdd]
  have hu : u.mem=s.mem := rfl
  have hrow := H.row p
  have hdiag : s.mem (word b (base+p.val*(2*n)+p.val))=enc e b (A p p) := by
    have hg := H p (colAug p)
    rw [colAug,block_left] at hg
    exact hg
  have hEnd : base+p.val*(2*n)+2*n≤base+n*(2*n) := by
    have hh := Nat.mul_le_mul_right (2*n) (show p.val+1≤n from p.isLt)
    rw [Nat.succ_mul] at hh
    omega
  have baseTmp := R.tmpGap
  have tmpFit := R.tmpFit
  have mGap := R.mulGap
  have sGap := R.subGap
  have Rn : ElimCommit.NormRoom b q (base+p.val*(2*n)) tmp X.length mul := by
    rw [show X.length=2*n from List.length_ofFn]
    exact ⟨by omega,tmpFit,R.width,by omega,.inl (by omega),.inl (by omega)⟩
  obtain ⟨v,hNorm,hNF,hVal⟩ := GaussNormalize.exec e X hp S.temp
    (by rw [show X.length=2*n from List.length_ofFn]; exact S.width) S.mul S.inv h148
    (by rw [hu]; exact hdiag) (by intro a; rw [hu]; exact hI a)
    (by intro a c; rw [hu]; exact hM a c) Rn (Cells.congr hu.symm hrow)
  have hNP : Exec (normPart q) s (normPrep.length+(10+11*X.length)) v :=
    .seq (block_exec _ _) hNorm
  have stN : stable s v := fun z hz => Rows.saved hNP z (normPart_saves q hz)
  have S' := S.keep stN
  have hfN : Row.Frame s v tmp (2*n) := by
    rw [show X.length=2*n from List.length_ofFn] at hNF
    exact hNF
  let w := execute sweepPrep v
  obtain ⟨Aw,hw,wm⟩ := prep_sweep S'
  have H' : Holds e w base A B := by
    intro i j
    rw [wm,hfN _ (.inl ?_)]
    · exact H i j
    · have mulb := Nat.mul_le_mul_right (2*n) (show i.val+1≤n from i.isLt)
      have hj := j.isLt
      rw [Nat.succ_mul] at mulb
      rw [word_exact (by omega)]
      omega
  have hBuf : Cells e w tmp (List.ofFn (normalized A B p)) := by
    have h := Cells.congr wm.symm hVal
    change Cells e w tmp _ at h
    have ee : (X.map (fun a => (A p p)⁻¹*a)) = List.ofFn (normalized A B p) := by
      rw [show X=List.ofFn (blockVal A B p) from rfl,List.map_ofFn]
      rfl
    exact ee ▸ h
  let vs := List.ofFn (blockVal A B)
  have Hw : GaussRows.Image e w base vs := rows_of _ H'.row
  have hi : vs.length<2^b := by
    have := R.width
    simp [vs]
    omega
  have Rs : GaussRows.Room b q (2*n) base tmp vs.length mul sub := by
    rw [show vs.length=n from List.length_ofFn]
    refine ⟨by omega,tmpFit,by omega,by omega,R.width,R.field,R.one,.inl baseTmp,?_,?_⟩
    · exact .inr mGap
    · exact .inr sGap
  have hMv := ElimRAM.preserves_table e (·*·) (by omega : mul+q*q≤2^b)
    (.inr (by omega) : tmp+2*n≤mul ∨ mul+q*q≤tmp) hfN hM
  have hSv := ElimRAM.preserves_table e (·-·) (by omega : sub+q*q≤2^b)
    (.inr (by omega) : tmp+2*n≤sub ∨ sub+q*q≤tmp) hfN hS
  have hw' : w.reg 130=word b vs.length := by simpa [vs] using hw
  obtain ⟨t,kt,he,hkt,hT,hFt⟩ := GaussRows.sweep e (colAug p) (normalized A B p) vs
    Aw hw' (by simpa using hi) Rs Hw hBuf
    (by intro a c; rw [wm]; exact hMv a c) (by intro a c; rw [wm]; exact hSv a c)
  have ht : Exec (sweepPart q) v (sweepPrep.length+kt) t := .seq (block_exec _ _) he
  refine ⟨t,_,.seq hNP ht,?_,of_sweep hT,?_,?_⟩
  · have : normPrep.length=6 := rfl
    have : sweepPrep.length=9 := rfl
    rw [show X.length=2*n from List.length_ofFn]
    simp only [vs,List.length_ofFn] at hkt
    rw [←Nat.mul_assoc 17 2 n] at hkt
    change kt≤(34*n+22)*n+1 at hkt
    rw [Nat.add_mul] at hkt ⊢
    omega
  · exact stN.trans (fun z hz => Rows.saved ht z (sweepPart_saves q hz))
  · intro a ha ha'
    exact (hFt a (by simpa [vs] using ha)).trans ((congrFun wm a).trans (hfN a ha'))

end WMI.TensorPrune.GaussControl
