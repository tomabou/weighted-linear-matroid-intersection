import WMI.PivotStart
import WMI.PivotField
import WMI.PivotUWrite

/-!
# A single resident packed dictionary with a scalar mirror of the left factor

The slot number is the chronological rank-one update number. Initializing
or flushing the buffer does not require overwriting the inactive slots.
Two temporary plane packets, two staging vectors and the read-only field
tables fit before the lower endpoint of the product's leased memory.
-/
namespace WMI.PivotCache.Mirror
open WMI.RAM WMI.Packed WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n u lanes k : ℕ}
  {s t : State b} {e : F ≃ Fin q} {C : Cache F r n}
  {hL : 0 < lanes} {hb : lanes ≤ b}

def head (u r : ℕ) := u+r*(r+1)

def layout (b u q r n lanes : ℕ) := Start.geometry b (head u r) q r n lanes

def table (u q r n lanes : ℕ) :=
  Start.scratch (head u r) q r n lanes + 2*q + (r+1) + (r+1)

def area (u q r n lanes : ℕ) : UWrite.Area where
  u := u
  cap := r+1
  plane := head u r
  stride := Start.leftStride q r
  base := Start.scratch (head u r) q r n lanes + 2*q
  v := Start.scratch (head u r) q r n lanes + 2*q + (r+1)
  sub := table u q r n lanes
  add := FieldInit.plus q (table u q r n lanes)
  mul := FieldInit.times q (table u q r n lanes)
  inv := FieldInit.inverse q (table u q r n lanes)

structure Tables (e : F ≃ Fin q) (A : UWrite.Area) (s : State b) : Prop where
  sub : Word.Table e (·-·) s A.sub
  add : Word.Table e (·+·) s A.add
  mul : Word.Table e (·*·) s A.mul
  inv : Append.Inverses e s A.inv

structure Ready (e : F ≃ Fin q) (C : Cache F r n) (s : State b)
    (hL : 0 < lanes) (hb : lanes ≤ b) (u : ℕ) : Prop where
  packed : Resident e C s hL hb (layout b u q r n lanes)
  fit : Start.offset (head u r) q r n lanes < 2^b
  old : ∀ i, Word.Cells e s (u+i.val*(r+1)) (C.history.map fun o => o.u i)
  tables : Tables e (area u q r n lanes) s

theorem table_end (u q r n lanes : ℕ) :
    table u q r n lanes + FieldInit.span q ≤ Start.offset (head u r) q r n lanes := by
  unfold table FieldInit.span Start.offset Start.spare
  rw [Nat.mul_assoc 3 q q]
  omega

theorem bounds (fit : Start.offset (head u r) q r n lanes < 2^b) (hk : k ≤ r) :
    UWrite.Bounds (area u q r n lanes) r q k b := by
  have bound := (table_end u q r n lanes).trans_lt fit
  unfold table FieldInit.span Start.scratch Start.address Start.right Start.leftStride head at bound
  constructor <;> try simp only [area, Start.leftStride, Start.scratch, Start.address, Start.right,
    table, FieldInit.plus, FieldInit.times, FieldInit.inverse, head]
  all_goals first | exact le_rfl | omega

theorem Ready.bounds (H : Ready e C s hL hb u) (hk : C.history.length ≤ r) :
    UWrite.Bounds (area u q r n lanes) r q C.history.length b :=
  Mirror.bounds H.fit hk

omit [Field F] in
private theorem table_read {op : F → F → F} {base lo : ℕ}
    (H : Word.Table e op s base)
    (fit : lo + FieldInit.span q ≤ 2^b)
    (h₁ : lo ≤ base) (h₂ : base + q*q ≤ lo + FieldInit.span q)
    (frame : ∀ a : Word b, lo ≤ a.val → a.val < lo + FieldInit.span q → t.mem a = s.mem a) :
    Word.Table e op t base := by
  intro x y
  have hd := Address.digit_lt (e x).isLt (e y).isLt
  unfold Address.digit at hd
  rw [Nat.mul_comm (e x).val q] at hd
  have h := H x y
  unfold Word.address at h ⊢
  have hv := word_exact (b:=b) (show base + q*(e x).val + (e y).val < 2^b by omega)
  rw [frame _ (by rw [hv]; omega) (by rw [hv]; omega)]
  exact h

theorem Tables.frame (H : Tables e (area u q r n lanes) s)
    (fit : table u q r n lanes + FieldInit.span q ≤ 2^b)
    (frame : ∀ a : Word b, table u q r n lanes ≤ a.val →
      a.val < table u q r n lanes + FieldInit.span q → t.mem a = s.mem a) :
    Tables e (area u q r n lanes) t := by
  constructor
  · apply table_read H.sub fit _ _ frame <;> simp only [area, FieldInit.span] <;> omega
  · apply table_read H.add fit _ _ frame <;> simp only [area, FieldInit.plus, FieldInit.span] <;> omega
  · apply table_read H.mul fit _ _ frame <;> simp only [area, FieldInit.times, FieldInit.span] <;> omega
  · intro x
    have hi := (e x).isLt
    have ha : table u q r n lanes ≤ (area u q r n lanes).inv + (e x).val ∧
        (area u q r n lanes).inv + (e x).val < table u q r n lanes + FieldInit.span q := by
      simp only [area, FieldInit.inverse, FieldInit.span]
      omega
    have hv := word_exact (ha.2.trans_le fit)
    rw [frame _ (by rw [hv]; exact ha.1) (by rw [hv]; exact ha.2)]
    exact H.inv x

/-- No transition invalidates the ROM by writing to the multiplication
workspace. After a flush the mirror is logically empty. -/
theorem Ready.flushed {lease : ℕ} (H : Ready e C s hL hb u)
    (P : Resident e C.flush t hL hb (layout b u q r n lanes))
    (frame : let G := layout b u q r n lanes
      PanelKernel.Frame s t G.offset.val lease G.addr G.ds r G.scratch q) :
    Ready e C.flush t hL hb u := by
  have he := table_end u q r n lanes
  refine ⟨P,H.fit,?_,H.tables.frame (he.trans H.fit.le) ?_⟩
  · intro i
    change Word.Cells _ _ _ []
    trivial
  · intro a h₁ h₂
    simp only [layout, Start.geometry, word_exact H.fit] at frame
    apply frame a
    · right
      unfold table Start.scratch at h₁
      rw [Nat.succ_mul] at h₁
      omega
    · right; unfold table at h₁; omega
    · exact Or.inl (h₂.trans_le he)

end WMI.PivotCache.Mirror
