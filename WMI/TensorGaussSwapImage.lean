import WMI.TensorGaussSwap
import WMI.TensorGaussStep
import WMI.TensorAugment

/-! Synchronous interpretation of both augmented halves after a physical
row exchange, and a row-to-Cells adapter for the normalization routines. -/
namespace WMI.TensorPrune.GaussSwap
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Gauss (Square reorder)

variable {F : Type} [Field F] {b q k base a c n : ℕ}
  {s t : State b} {e : F ≃ Fin q}

def atRow (base k : ℕ) (i : Fin k) : ℕ := base+i.val*(2*k)

/-- Left and right squares share row stride 2k. -/
def Image (e : F ≃ Fin q) (s : State b) (base : ℕ) (A B : Square F k) : Prop :=
  ∀ i j : Fin k,
    s.mem (word b (atRow base k i+j.val)) = enc e b (A i j) ∧
    s.mem (word b (atRow base k i+k+j.val)) = enc e b (B i j)

private theorem row_end (i : Fin k) : atRow base k i+2*k≤base+k*(2*k) := by
  unfold atRow
  have hi := Nat.mul_le_mul_right (2*k) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hi
  omega

theorem room_rows (i j : Fin k) (fit : base+k*(2*k)≤2^b) (hwidth : 2*k<2^b) :
    Room b (atRow base k i) (atRow base k j) (2*k) := by
  have hi := row_end (base:=base) i
  have hj := row_end (base:=base) j
  have hp : 0<k := Nat.zero_lt_of_lt i.isLt
  refine ⟨by omega,by omega,hi.trans fit,hj.trans fit,hwidth,by omega,?_⟩
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · apply Or.inr;apply Or.inl
    have h := Nat.mul_le_mul_right (2*k) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at h
    unfold atRow;omega
  · exact Or.inl (by simp [atRow,eq])
  · apply Or.inr;apply Or.inr
    have h := Nat.mul_le_mul_right (2*k) (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at h
    unfold atRow;omega

theorem rows_read (i j : Fin k) (fit : base+k*(2*k)≤2^b)
    (fr : Outside s t (atRow base k i) (atRow base k j) (2*k))
    (V : View s t (atRow base k i) (atRow base k j) (2*k))
    (r : Fin k) {col : ℕ} (hc : col<2*k) :
    t.mem (word b (atRow base k r+col)) =
      s.mem (word b (atRow base k (Equiv.swap i j r)+col)) := by
  by_cases h : r=i
  · subst r
    rw [Equiv.swap_apply_left]
    exact (V col hc).1
  by_cases h' : r=j
  · subst r
    rw [Equiv.swap_apply_right]
    exact (V col hc).2
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  have hexact : (word b (atRow base k r+col)).val = atRow base k r+col := by
    have a := row_end (base:=base) r
    exact word_exact (by omega)
  have away (u : Fin k) (ne : r≠u) :
      atRow base k r+col < atRow base k u ∨ atRow base k u+2*k ≤ atRow base k r+col := by
    rcases lt_trichotomy r.val u.val with lt|eq|gt
    · have h := Nat.mul_le_mul_right (2*k) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h
      unfold atRow
      omega
    · exact False.elim (ne (Fin.ext eq))
    · have h := Nat.mul_le_mul_right (2*k) (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at h
      unfold atRow
      omega
  exact fr _ (by rw [hexact]; exact away i h) (by rw [hexact]; exact away j h')

omit [Field F] in
theorem Image.reorder {A B : Square F k} (I : Image e s base A B)
    (i j : Fin k) (fit : base+k*(2*k)≤2^b)
    (fr : Outside s t (atRow base k i) (atRow base k j) (2*k))
    (V : View s t (atRow base k i) (atRow base k j) (2*k)) :
    Image e t base (reorder i j A) (reorder i j B) := by
  intro r a
  have lo : a.val<2*k := by have := a.isLt;omega
  have hi : k+a.val<2*k := by have := a.isLt;omega
  refine ⟨(rows_read i j fit fr V r lo).trans (I (Equiv.swap i j r) a).1,?_⟩
  rw [Nat.add_assoc,rows_read i j fit fr V r hi,← Nat.add_assoc]
  exact (I (Equiv.swap i j r) a).2

omit [Field F] in
theorem exec_image {A B : Square F k} (I : Image e s base A B)
    (i j : Fin k) (fit : base+k*(2*k)≤2^b) (width : 2*k<2^b)
    (R : Args s (atRow base k i) (atRow base k j) (2*k)) :
    ∃ t, Exec code s (ticks (atRow base k i) (atRow base k j) (2*k)) t ∧
      Outside s t (atRow base k i) (atRow base k j) (2*k) ∧
      Image e t base (reorder i j A) (reorder i j B) ∧
      (∀ z : Reg, z.val<150 ∨ 150<z.val∧z.val<154 ∨ 159<z.val → t.reg z=s.reg z) := by
  obtain ⟨t,run,fr,V⟩ := exec R (room_rows i j fit width)
  exact ⟨t,run,fr,I.reorder i j fit fr V,fun z h=>Rows.saved run z (saves z h)⟩

theorem Image.fromAugment {H : ℕ} {M : Matrix (Fin H) (Fin k) F} {J : Fin k → Fin H}
    (I : Augment.Image e s base M J) : Image e s base (Augment.Selected M J) 1 := by
  intro i j
  exact ⟨(I i j).1,by simpa only [atRow,Matrix.one_apply] using (I i j).2⟩

def rowValues (A B : Square F k) (i : Fin k) : List F :=
  List.ofFn (fun j => A i j) ++ List.ofFn (fun j => B i j)

omit [Field F] in
@[simp] theorem rowValues_length (A B : Square F k) (i : Fin k) :
    (rowValues A B i).length=2*k := by simp [rowValues,Nat.two_mul]

omit [Field F] in
theorem cells_of_pointwise {xs : List F} {addr : ℕ}
    (h : ∀ i : Fin xs.length, s.mem (word b (addr+i.val))=enc e b (xs.get i)) :
    Cells e s addr xs := by
  induction xs generalizing addr with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by simpa using h ⟨0,by simp⟩,ih ?_⟩
    intro j
    have he := h j.succ
    change s.mem (word b (addr+(j.val+1)))=enc e b (xs.get j) at he
    simpa only [Nat.add_assoc,Nat.add_comm 1 j.val] using he

omit [Field F] in
theorem Image.cells {A B : Square F k} (I : Image e s base A B) (i : Fin k) :
    Cells e s (atRow base k i) (rowValues A B i) := by
  refine cells_of_pointwise ?_
  intro j
  by_cases h : j.val<k
  · let z : Fin k := ⟨j.val,h⟩
    have hL : j.val<(List.ofFn (fun a => A i a)).length := by simpa
    rw [List.get_eq_getElem]
    unfold rowValues
    rw [List.getElem_append_left hL]
    simpa only [List.getElem_ofFn] using (I i z).1
  · have hJ : j.val<2*k := by simpa using j.isLt
    let z : Fin k := ⟨j.val-k,by omega⟩
    rw [List.get_eq_getElem]
    unfold rowValues
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_ofFn,List.getElem_ofFn]
    have loc : j.val=k+z.val := by dsimp [z];omega
    have loc' : atRow base k i+j.val=atRow base k i+k+z.val := by omega
    rw [loc']
    exact (I i z).2

omit [Field F] in
theorem cells_get {xs : List F} {p : ℕ} (X : Cells e s p xs) (i : Fin xs.length) :
    s.mem (word b (p+i.val)) = enc e b (xs.get i) := by
  induction xs generalizing p with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases (by simpa using X.1) (fun j => ?_) i
    change s.mem (word b (p+(j.val+1)))=enc e b (xs.get j)
    simpa only [Nat.add_assoc,Nat.add_comm 1 j.val] using ih X.2 j

omit [Field F] in
theorem View.cells {X Y : List F} (V : View s t a c n)
    (ha : X.length=n) (hc : Y.length=n) (A : Cells e s a X) (C : Cells e s c Y) :
    Cells e t a Y ∧ Cells e t c X := by
  -- A small address-local bridge, no semantic cost.
  constructor
  · apply cells_of_pointwise
    intro j
    rw [(V j.val (j.isLt.trans_le hc.le)).1]
    exact cells_get C j
  · apply cells_of_pointwise
    intro j
    rw [(V j.val (j.isLt.trans_le ha.le)).2]
    exact cells_get A j

end WMI.TensorPrune.GaussSwap
