import WMI.TensorGaussControl

/-! The native controller searches the actual strided column, uses its
returned address for a charged row exchange, and hence installs a nonzero
diagonal without any supplied pivot trace. -/
namespace WMI.TensorPrune.GaussControl
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.TensorPrune.Gauss (Good Square reorder)
open WMI.TensorPrune.GaussImage WMI.TensorPrune.GaussPivot
variable {F : Type} [Field F] [DecidableEq F] {b q n : ℕ} {s : State b}

def chooseCode (e : F ≃ Fin q) : Cmd := .seq (scanPart e) swapPart

theorem find_swap (e : F ≃ Fin q) {base tmp mul sub inv : ℕ} {K A B : Square F n}
    (p : Fin n) (S : Args s base n p.val (n-p.val) tmp mul sub inv)
    (P : Holds e s base A B) (G : Good K A B p.val)
    (hf : base+n*(2*n)≤2^b) (hw : 2*n<2^b) (hq : q≤2^b) (hb : 1<2^b) :
    ∃ (t : State b) (k : ℕ) (j : Fin n), Exec (chooseCode e) s k t ∧ k≤27*n+20 ∧
      p.val≤j.val ∧ A j p≠0 ∧ Holds e t base (reorder p j A) (reorder p j B) ∧
      t.reg 110=word b (base+p.val*(2*n)) ∧ stable s t ∧
      Row.Frame s t base (n*(2*n)) := by
  let u := execute scanPrep s
  obtain ⟨ua,uc,up,ui,ur,um⟩ := prep_scan S
  have Pu : Holds e u base A B := by
    intro i j
    rw [um]
    exact P i j
  have hN : n<2^b := by omega
  have ur' : u.reg 153=word b (column A p).length := by
    simpa [column] using ur
  obtain ⟨v,k,z,he,hk,hm,hval,_,_,haddr⟩ := GaussScan.find (e:=e) uc up ui ur'
    (physical_column Pu p) (nonzero_column G)
    (by simp [column]; have := p.isLt; omega) hq hb
  have hScan : Exec (scanPart e) s (scanPrep.length+k) v := .seq (block_exec _ _) he
  have hs : stable s v := fun r hr => Rows.saved hScan r (scanPart_saves e hr)
  have Sv := S.keep hs
  have va : v.reg 110=word b (base+p.val*(2*n)) :=
    (Rows.saved he 110 (scan_saves e (by decide))).trans ua
  let z' : Fin (n-p.val) := ⟨z.val,by simpa [column] using z.isLt⟩
  let j := suffixAt p z'
  have hj : p.val≤j.val := Nat.le_add_right _ _
  have hz : A j p≠0 := by
    change (List.ofFn (fun a => A (suffixAt p a) p))[z.val] ≠ 0 at hval
    simpa only [List.getElem_ofFn,j,z'] using hval
  have ha : v.reg 150=word b (base+j.val*(2*n)+p.val) := by
    rw [haddr]
    congr 1
    change base + p.val * (2*n) + p.val+z.val*(2*n) = base+(p.val+z.val)*(2*n)+p.val
    rw [Nat.add_mul]
    omega
  have jfit : base+j.val*(2*n)+p.val<2^b := by
    have hh := Nat.mul_le_mul_right (2*n) (show j.val+1≤n from j.isLt)
    have := p.isLt
    rw [Nat.succ_mul] at hh
    omega
  let w := execute swapPrep v
  obtain ⟨W,wm⟩ := prep_swap Sv va ha jfit
  have Pw : Holds e w base A B := by
    intro a c
    rw [wm,hm,um]
    exact P a c
  obtain ⟨t,ht,hFr,hR,keep⟩ := GaussSwap.exec_image (to_swap Pw) p j hf hw W
  have ht' : Exec swapPart v (swapPrep.length+GaussSwap.ticks
      (GaussSwap.atRow base n p) (GaussSwap.atRow base n j) (2*n)) t :=
    .seq (block_exec _ _) ht
  have Fr : Row.Frame s t base (n*(2*n)) := by
    intro a h
    have bound (i : Fin n) : base≤GaussSwap.atRow base n i ∧
        GaussSwap.atRow base n i+2*n≤base+n*(2*n) := by
      have hh := Nat.mul_le_mul_right (2*n) (show i.val+1≤n from i.isLt)
      rw [Nat.succ_mul] at hh
      unfold GaussSwap.atRow
      omega
    have hP := bound p
    have hJ := bound j
    exact (hFr a (by omega) (by omega)).trans ((congrFun wm a).trans
      ((congrFun hm a).trans (congrFun um a)))
  have ticks : GaussSwap.ticks (GaussSwap.atRow base n p) (GaussSwap.atRow base n j) (2*n)
      ≤ 18*n+7 := by
    unfold GaussSwap.ticks
    split <;> omega
  refine ⟨t,_,j,.seq hScan ht',?_,hj,hz,of_swap hR,?_,?_,Fr⟩
  · have hSc : scanPrep.length=6 := rfl
    have hSw : swapPrep.length=3 := rfl
    simp only [column,List.length_ofFn] at hk
    omega
  · exact (Rows.saved ht' 110 (swapPart_saves (.inr rfl))).trans va
  · exact hs.trans (fun r h => Rows.saved ht' r (swapPart_saves (.inl h)))

end WMI.TensorPrune.GaussControl
