import WMI.CostProfileZeroBoot

namespace WMI.Cost.ProfileDriver.Zero
open WMI.RAM WMI.Packed WMI.TensorPrune WMI.TensorPrune.Input WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q r n h bits : ℕ} {s t : State b}

def flatInput (A B : Matrix (Fin r) (Fin n) F) : Matrix (Fin (r*r)) (Fin n) F :=
  Matrix.of fun i j => productColumn A B j (finProdFinEquiv.symm i)

theorem padded_cell (A B : Matrix (Fin r) (Fin n) F) (hr : r*r≤height h)
    (i : Fin (height h)) (j : Fin n) :
    paddedInput A B hr i j =
      if hh : i.val<r*r then flatInput A B ⟨i.val,hh⟩ j else 0 := rfl

theorem sorted_flat (e : F ≃ Fin q) (a : WMI.Contract.Problem F r n)
    (ord : Equiv.Perm (Fin n)) (H : WMI.TensorPrune.SortedInput.Result e a s t ord) :
    let v := WMI.TensorPrune.Setup.layout q r n
    let g := Boot.layout v q n (height h) h (2^bits)
    PackedMat e t g v.tensor
      (flatInput (WMI.Cost.ProfileOrder.columns a.left ord) (WMI.Cost.ProfileOrder.columns a.right ord)) := by
  intro v g row j hj lane hl hp
  let pair := finProdFinEquiv.symm row
  let i := pair.1
  let k := pair.2
  have eq : finProdFinEquiv (i,k)=row :=
    finProdFinEquiv.apply_symm_apply row
  rw [←eq]
  have elem := H.tensors i k j hj lane hl hp
  have addr : v.tensor+(finProdFinEquiv (i,k)).val*rowWords g q+j*q =
      tensorAddr v q r n i.val k.val j := by
    change v.tensor+(k.val+r*i.val)*(packets v n*q)+j*q = _
    unfold tensorAddr
    ring
  rw [addr]
  simp only [flatInput,Matrix.of_apply,Equiv.symm_apply_apply]
  exact elem

theorem pad_resident (e : F ≃ Fin q) (v : Geometry)
    (A B : Matrix (Fin r) (Fin n) F) (hr : r*r≤height h)
    (H : Header (Boot.layout v q n (height h) h (2^bits)) s)
    (rank : s.mem (word b 0)=word b r)
    (ptr : s.mem (word b ((Boot.layout v q n (height h) h (2^bits)).ptr 1))=word b v.tensor)
    (data : PackedMat e s (Boot.layout v q n (height h) h (2^bits)) v.tensor (flatInput A B))
    (hL : v.lanes≤b) (hb : 0<b) (hfit : Boot.finish v q n (height h) h<2^b) :
    let g := Boot.layout v q n (height h) h (2^bits)
    ∃ t, Exec (code e) s (16+(3*q+4)*count v r n (height h)) t ∧
      WMI.Cost.Merge.Frame s t (atStart v q r n) (count v r n (height h)*q) ∧
      Header g t ∧ (∀ a : Reg, a.val<156 ∨ 165<a.val → t.reg a=s.reg a) ∧
      Resident e t g 1 v.tensor (paddedInput A B hr) := by
  let g := Boot.layout v q n (height h) h (2^bits)
  have arena : Arena g b (height h) (2*height h) := Boot.arena v hfit
  have zPos : 0<height h := by rw [height_eq];exact Nat.two_pow_pos _
  have nz : height h+1<2^b := by have := arena.ptrFit;omega
  have sf : Boot.stack v q n (height h)<2^b := by
    have hg := arena.ptrFit
    change Boot.stack v q n (height h)+h+2*height h<2^b at hg
    omega
  obtain ⟨t,run,fr,G,kept,hs⟩ := exec e v H rank ptr hr nz hL hb sf
  have frameEnd : atStart v q r n+count v r n (height h)*q = Boot.stack v q n (height h) := by
    unfold atStart count Boot.stack
    rw [Nat.mul_assoc (height h-r*r),Nat.add_assoc,←Nat.add_mul,show r*r+(height h-r*r)=height h by omega]
  have he : atStart v q r n≤Boot.stack v q n (height h) := by omega
  have hf' : g.ptr 1<2^b := by
    have := arena.ptrFit
    unfold Layout.ptr
    omega
  refine ⟨t,run,fr,G,kept,⟨?_,?_⟩⟩
  · have toe : Boot.stack v q n (height h) ≤ g.ptr 1 := by
      unfold Layout.ptr g Boot.layout
      simp
      omega
    rw [fr _ (.inr (by rw [word_exact hf'];omega))]
    exact ptr
  · have da : PackedMat e t g v.tensor (flatInput A B) :=
      data.frame (show atStart v q r n≤2^b from he.trans sf.le) (fun w hw => fr w (Or.inl hw.2))
    intro i p hp lane hl hs'
    change Enc (Image.codec e) t (word b (v.tensor+i.val*rowWords g q+p*q)) lane
      (paddedInput A B hr i (⟨p*v.lanes+lane.val,hs'⟩ : Fin n))
    rw [padded_cell A B hr]
    by_cases hi : i.val<r*r
    · rw [dite_eq_left hi]
      exact da ⟨i.val,hi⟩ p hp lane hl hs'
    · rw [dite_eq_right hi]
      let j := i.val-r*r
      have hj : j+1≤height h-r*r := by
        have := i.isLt
        unfold j
        omega
      have hP : j*g.packets+p<count v r n (height h) := by
        have hp0 : p<g.packets := hp
        have hh := Nat.mul_le_mul_right g.packets hj
        rw [Nat.succ_mul] at hh
        unfold count
        change j*g.packets+p < (height h-r*r)*g.packets
        omega
      have hv : i.val=r*r+j := by unfold j;omega
      have addr : v.tensor+i.val*rowWords g q+p*q =
          atStart v q r n+(j*g.packets+p)*q := by
        rw [hv]
        unfold atStart rowWords
        change v.tensor+(r*r+j)*(g.packets*q)+p*q = v.tensor+(r*r)*(g.packets*q)+(j*g.packets+p)*q
        ring
      rw [addr]
      exact hs _ hP lane hl

end WMI.Cost.ProfileDriver.Zero

