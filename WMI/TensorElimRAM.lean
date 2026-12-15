import WMI.TensorEliminate
import WMI.PivotField
import WMI.TensorRow

/-! Charged scalar row axpy for the small selected-column elimination,
with explicit encoded finite-field tables. -/
namespace WMI.TensorPrune.ElimRAM

open WMI.RAM WMI.Packed.Walk
open WMI.PivotCache.Word

variable {F : Type} [Field F] {b q : ℕ}

def body : List Op :=
  [.load 177 171,.alu .mul 179 176 173,.alu .add 179 174 179,
    .alu .add 179 179 177,.load 177 179,
    .load 178 170,.alu .mul 179 176 178,.alu .add 179 175 179,.alu .add 179 179 177,
    .load 178 179,.store 170 178,.lit 180 1,.alu .add 170 170 180,
    .alu .add 171 171 180,.alu .sub 172 172 180]

def code : Cmd := .loop 172 (block body)

structure Args (e : F ≃ Fin q) (s : State b) (x p m d times minus : ℕ) (α : F) : Prop where
  xPtr : s.reg 170 = word b x
  pPtr : s.reg 171 = word b p
  len : s.reg 172 = word b d
  coeff : s.reg 173 = enc e b α
  mulPtr : s.reg 174 = word b times
  subPtr : s.reg 175 = word b minus
  size : s.reg 176 = word b m

structure Room (b q x p d times minus : ℕ) : Prop where
  xFit : x+d≤2^b
  pFit : p+d≤2^b
  mFit : times+q*q≤2^b
  sFit : minus+q*q≤2^b
  countFit : d<2^b
  qFit : q<2^b
  oneFit : 1<2^b
  apartP : x+d≤p ∨ p+d≤x
  apartM : x+d≤times ∨ times+q*q≤x
  apartS : x+d≤minus ∨ minus+q*q≤x

omit [Field F] in
theorem preserves_table (e : F ≃ Fin q) (op : F → F → F)
    {s t : State b} {x d tab : ℕ} (fits : tab+q*q ≤ 2^b)
    (hne : x+d≤tab ∨ tab+q*q≤x) (hm : Row.Frame s t x d) :
    Table e op s tab → Table e op t tab := by
  intro H α β
  rw [hm]
  · exact H α β
  · have ha := (e α).isLt
    have hb := (e β).isLt
    have hc := Nat.mul_le_mul_left q (show (e α).val+1≤q by omega)
    rw [Nat.mul_succ] at hc
    unfold address
    rw [word_exact (by omega)]
    omega

theorem step (e : F ≃ Fin q) {s : State b} {x p times minus d : ℕ} {α X V : F}
    (h : Args e s x p q (d+1) times minus α)
    (hr : Room b q x p (d+1) times minus)
    (hm : Table e (·*·) s times) (hs : Table e (·-·) s minus)
    (hx : s.mem (word b x) = enc e b X) (hp : s.mem (word b p) = enc e b V) :
    let t := execute body s
    Args e t (x+1) (p+1) q d times minus α ∧
      t.mem = (s.write (word b x) (enc e b (X-α*V))).mem := by
  intro t
  have hmul : s.mem (Bin.eval .add
      (Bin.eval .add (s.reg 174) (Bin.eval .mul (s.reg 176) (s.reg 173)))
      (s.mem (s.reg 171))) = enc e b (α*V) := by
    rw [h.mulPtr,h.size,h.coeff,h.pPtr,hp]
    simp only [enc,wAdd,wMul]
    exact hm α V
  have hsub : s.mem (Bin.eval .add
      (Bin.eval .add (s.reg 175) (Bin.eval .mul (s.reg 176) (s.mem (s.reg 170))))
      (enc e b (α*V))) = enc e b (X-α*V) := by
    rw [h.subPtr,h.size,h.xPtr,hx]
    simp only [enc,wAdd,wMul]
    exact hs X (α*V)
  refine ⟨⟨?_,?_,?_,h.coeff,h.mulPtr,h.subPtr,h.size⟩,?_⟩
  · change Bin.eval .add (s.reg 170) (word b 1) = _
    rw [h.xPtr,wAdd]
  · change Bin.eval .add (s.reg 171) (word b 1) = _
    rw [h.pPtr,wAdd]
  · change Bin.eval .sub (s.reg 172) (word b 1) = _
    rw [h.len,wSub hr.countFit (by omega)]
    rfl
  · change (s.write (s.reg 170) (s.mem (Bin.eval .add
      (Bin.eval .add (s.reg 175) (Bin.eval .mul (s.reg 176) (s.mem (s.reg 170))))
      (s.mem (Bin.eval .add (Bin.eval .add (s.reg 174) (Bin.eval .mul (s.reg 176) (s.reg 173)))
        (s.mem (s.reg 171))))))).mem = _
    rw [hmul,hsub,h.xPtr]

omit [Field F] in
theorem cells_frame (e : F ≃ Fin q) {s t : State b} {p : ℕ} {xs : List F}
    (hf : ∀ i<xs.length, t.mem (word b (p+i))=s.mem (word b (p+i))) :
    Cells e s p xs → Cells e t p xs := by
  induction xs generalizing p with
  | nil => intro; trivial
  | cons x xs ih =>
    intro h
    constructor
    · simpa using (hf 0 (by simp)).trans h.1
    · apply ih _ h.2
      intro j hj
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using hf (j+1) (by simpa using hj)

theorem line (e : F ≃ Fin q) {s : State b} {x p times minus d : ℕ} (α : F)
    (h : Args e s x p q d times minus α)
    (hr : Room b q x p d times minus)
    (hm : Table e (·*·) s times) (hs : Table e (·-·) s minus)
    (X V : List F) (hXL : X.length=d) (hVL : V.length=d)
    (hx : Cells e s x X) (hv : Cells e s p V) :
    ∃ t, Exec code s (1+17*d) t ∧ Row.Frame s t x d ∧
      Args e t (x+d) (p+d) q 0 times minus α ∧
      Cells e t x (List.zipWith (fun c v => c-α*v) X V) := by
  induction d generalizing s x p X V with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hXL
    obtain rfl := List.length_eq_zero_iff.mp hVL
    exact ⟨s,.stop h.len,fun _ _ => rfl,by simpa using h,trivial⟩
  | succ d ih =>
    cases X with
    | nil => simp at hXL
    | cons A As =>
      cases V with
      | nil => simp at hVL
      | cons C Cs =>
        simp only [List.length_cons, Nat.add_left_inj] at hXL hVL
        let u := execute body s
        obtain ⟨hU,hmem⟩ := step e h hr hm hs hx.1 hv.1
        have hfm : Row.Frame s u x 1 := by
          intro z hz
          rw [hmem,State.write_ne]
          intro eq
          rw [eq,word_exact (by have := hr.xFit; omega)] at hz
          omega
        have hx' : u.mem (word b x) = enc e b (A-α*C) := by rw [hmem,State.write_eq]
        have hRoom : Room b q (x+1) (p+1) d times minus := by
          cases hr
          constructor <;> first | assumption | omega
        have hv' : Cells e u (p+1) Cs := by
          apply cells_frame e _ hv.2
          intro j hj
          apply hfm
          have ha := hr.apartP
          have hb := hr.pFit
          rw [word_exact (by omega)]
          omega
        have hxTail : Cells e u (x+1) As := by
          apply cells_frame e _ hx.2
          intro j hj
          apply hfm
          have hb := hr.xFit
          rw [word_exact (by omega)]
          omega
        have hm' := preserves_table e (·*·) hr.mFit
          (d := 1) (hne := by have := hr.apartM; omega) hfm hm
        have hs' := preserves_table e (·-·) hr.sFit
          (d := 1) (hne := by have := hr.apartS; omega) hfm hs
        obtain ⟨t,ht,hf,hfinal,hcells⟩ := ih hU hRoom hm' hs' As Cs hXL hVL hxTail hv'
        refine ⟨t,?_,?_,?_,?_⟩
        · rw [show 1+17*(d+1) = 1+body.length+1+(1+17*d) by simp [body];omega]
          exact .more (h.len ▸ wNonzero hr.countFit (Nat.succ_pos _)) (block_exec _ _) ht
        · intro z hz
          exact (hf z (by omega)).trans (hfm z (by omega))
        · simpa [Nat.add_assoc,Nat.add_comm 1 d] using hfinal
        · refine ⟨?_,hcells⟩
          rw [hf _ (Or.inl ?_),hx']
          have ht := hr.xFit
          rw [word_exact (by omega)]
          omega

theorem compiled (e : F ≃ Fin q) {s : State b} {x p times minus d : ℕ} (α : F)
    (h : Args e s x p q d times minus α) (hr : Room b q x p d times minus)
    (hm : Table e (·*·) s times) (hs : Table e (·-·) s minus)
    (X V : List F) (hXL : X.length=d) (hVL : V.length=d)
    (hx : Cells e s x X) (hv : Cells e s p V) (hpc : code.span < 2^b) :
    ∃ t, RAM.run (compile code) (2+17*d) (word b 0) s = some t ∧ Row.Frame s t x d ∧
      Args e t (x+d) (p+d) q 0 times minus α ∧
      Cells e t x (List.zipWith (fun c v => c-α*v) X V) := by
  obtain ⟨t,he,hf,hargs,hv⟩ := line e α h hr hm hs X V hXL hVL hx hv
  exact ⟨t,by rw [show 2+17*d = (1+17*d)+1 by omega]; exact he.run_compile hpc,hf,hargs,hv⟩

end WMI.TensorPrune.ElimRAM
