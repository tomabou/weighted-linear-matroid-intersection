import WMI.StepTransposeTailCold
import WMI.PivotIndexIota
import WMI.PivotIndexRect

/-! Reorder whole packed rows by an actual physical index tape. Applied
before transposition this changes basis slots; applied between the two
transposes it changes the permanent-column order. The sort itself is a
separate Step controller. -/
namespace WMI.StepTranspose.PriorityRows
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache

variable {F : Type} {b q H oldRows rows cols src dst rp cp : ℕ}
  {s : State b} {e : F ≃ Fin q}

def ids (ρ : Fin rows → Fin oldRows) (i : ℕ) : ℕ := if h : i<rows then (ρ ⟨i,h⟩).val else 0

def command := IndexCopy.rectangle

def ticks (q H rows cols : ℕ) :=
  1+rows*(10+Rows.parts cols (2^H)*(11+7*q))

/-- The column tape is the numeric iota 0,1,... in packet coordinates,
not a list of scalar columns. Its independent fixed producer is
`IndexCopy.iota_exec`. Each destination row uses the supplied old slot. -/
theorem exec (e : F ≃ Fin q) (ρ : Fin rows → Fin oldRows) (hb : 2^H≤b)
    (X : Fin oldRows → Fin cols → F)
    (A : IndexCopy.RectArgs s q src rp cp (Rows.stride cols q (2^H)) q dst rows
      (Rows.parts cols (2^H)))
    (R : IndexCopy.RectRoom b q src rp cp (Rows.stride cols q (2^H)) q dst rows
      (Rows.parts cols (2^H)) (ids ρ) id)
    (RI : IndexCopy.Index s rp rows (ids ρ))
    (CI : IndexCopy.Index s cp (Rows.parts cols (2^H)) id)
    (I : Planes.FieldImage e s src H oldRows cols hb X) :
    ∃ t, Exec command s (ticks q H rows cols) t ∧
      Gather.Outside s t dst (rows*(Rows.parts cols (2^H)*q)) ∧
      Planes.FieldImage e t dst H rows cols hb (fun i j => X (ρ i) j) := by
  obtain ⟨t,run,_,frame,copy⟩ := IndexCopy.rect_exec A R RI CI
  have bill : IndexCopy.rectCost q rows (Rows.parts cols (2^H)) = ticks q H rows cols := by
    unfold ticks IndexCopy.rectCost IndexCopy.lineCost;ring
  rw [bill] at run
  refine ⟨t,run,frame,?_⟩
  intro i j a
  have old := I (ρ i) j a
  have hL := Nat.two_pow_pos H
  have hp : j.val/(2^H)<Rows.parts cols (2^H) :=
    (Nat.div_lt_iff_lt_mul hL).mpr (j.isLt.trans_le (Rect.cover cols _ hL))
  have hc := copy i.val i.isLt (j.val/(2^H)) hp (e a).val (e a).isLt
  have hid : ids ρ i.val=(ρ i).val := by simp [ids,i.isLt]
  rw [hid] at hc
  unfold hit slot Image.codec Rect.slot at old ⊢
  dsimp only at old ⊢
  rw [wAdd] at old ⊢
  unfold Rows.stride at hc
  simp only [id_eq] at hc
  rw [show dst+(i.val*Rows.parts cols (2^H)+j.val/(2^H))*q+(e a).val =
    dst+i.val*(Rows.parts cols (2^H)*q)+(j.val/(2^H))*q+(e a).val by ring]
  rw [hc]
  rw [show src+(ρ i).val*(Rows.parts cols (2^H)*q)+(j.val/(2^H))*q+(e a).val =
    src+((ρ i).val*Rows.parts cols (2^H)+j.val/(2^H))*q+(e a).val by ring]
  exact old

theorem compiled (e : F ≃ Fin q) (ρ : Fin rows → Fin oldRows) (hb : 2^H≤b)
    (X : Fin oldRows → Fin cols → F)
    (A : IndexCopy.RectArgs s q src rp cp (Rows.stride cols q (2^H)) q dst rows
      (Rows.parts cols (2^H)))
    (R : IndexCopy.RectRoom b q src rp cp (Rows.stride cols q (2^H)) q dst rows
      (Rows.parts cols (2^H)) (ids ρ) id)
    (RI : IndexCopy.Index s rp rows (ids ρ))
    (CI : IndexCopy.Index s cp (Rows.parts cols (2^H)) id)
    (I : Planes.FieldImage e s src H oldRows cols hb X) (pc : command.span < 2^b) :
    ∃ t, RAM.run (compile command) (ticks q H rows cols+1) (word b 0) s = some t ∧
      Gather.Outside s t dst (rows*(Rows.parts cols (2^H)*q)) ∧
      Planes.FieldImage e t dst H rows cols hb (fun i j => X (ρ i) j) := by
  obtain ⟨t,run,frame,out⟩ := exec e ρ hb X A R RI CI I
  exact ⟨t,run.run_compile pc,frame,out⟩

end WMI.StepTranspose.PriorityRows
