import WMI.SearchTallCost
import WMI.PivotReverseVCell

/-!
# Exact interpretation of the two compact transposes

First apply `Tall.code` to the current transposed factor tape Vᵀ.
The same primitive can transpose *back* on the actual product
stride, using an identity row selector only. No logical row is
duplicated to reach a packet boundary.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}

omit [Field K] in
theorem factor (image : ReverseV.Image enc C s src H hb)
    (map : ∀ i : Fin a, ids i.val=(R i).val) :
    source enc s src (ReverseV.stride r q H) H hb ids (fun i j => C.right j (R i)) := by
  intro i j
  rw [map]
  exact image j (R i)

theorem operand (out : Full enc s (lease+x*q) H (fun i j => Y j i))
    (fit : lease<2^b) (l : Fin b) (hl : l.val<2^H) :
    Call.InMatrix enc s (word b lease) l x
      (MatrixTape.slice (Rows.parts a (2^H)) Y 0 (2^H) l) := by
  intro i j
  rw [word_exact fit,MatrixTape.slice,Matrix.of_apply]
  exact out i j l hl

theorem correction (first : ∀ l : Fin b, l.val<2^H →
      Call.InMatrix enc s (word b lease) l 0 A)
    (second : Full enc s (lease+y*k*q) H (fun i j => Y j i))
    (mul : Call.Product enc s t (word b lease) bank 0 (y*k) y k (Rows.parts a (2^H)) p stride)
    (fit : lease<2^b) :
    source enc t p stride H hb id (fun j i => (A*Y) j i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,result⟩ := mul
  intro j i
  let l := PlaneFlush.lane i (Nat.two_pow_pos H) hb
  let col : Fin (Rows.parts a (2^H)) := ⟨i.val/2^H,PanelWalk.covers (Nat.two_pow_pos _) i⟩
  have loc : MatrixTape.column 0 (2^H) col l=i.val := by
    change 0+i.val/2^H*2^H+i.val%2^H=i.val
    rw [Nat.zero_add,Nat.mul_comm,Nat.div_add_mod]
  have hi : MatrixTape.column 0 (2^H) col l<a := loc.trans_lt i.isLt
  have value := result l A _ (first _ (Nat.mod_lt _ (Nat.two_pow_pos H)))
    (operand second fit _ (Nat.mod_lt _ (Nat.two_pow_pos H))) j col
  rw [MatrixTape.slice_mul,dite_eq_left hi,show
    (⟨MatrixTape.column 0 (2^H) col l,hi⟩ : Fin a)=i from Fin.ext loc] at value
  exact value

theorem resultRoom {p₀ : Word b}
    (image : Call.Product enc s t p₀ bank 0 (y*k) y k (Rows.parts a (2^H)) p stride)
    (le : p₀.val+bank≤buf) (fit : buf+y*(Rows.parts a (2^H)*q)≤2^b)
    (low : table+max y (Rows.parts a (2^H))≤buf) :
    IndexCopy.RectRoom b q p table table stride q buf y (Rows.parts a (2^H)) id id := by
  obtain ⟨_,_,_,width,top,_,rows,cols,Q,_⟩ := image
  refine ⟨Q,rows,cols,fit,by omega,by omega,?_⟩
  intro i hi j hj
  have r := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi)
  have c := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at r c
  simp only [id_eq]
  omega

end WMI.Search.Gather.Tall
