import WMI.PackedTileSpill

/-! Coordinate-wise progress invariant for the native row/packet/history
loops. Closed strips have the complete sum; the unique active rectangle
contains its currently executed prefix; every not-yet-visited packet
contains the field zero. -/
namespace WMI.Packed.Tile
variable {F : Type} [Field F] {p k w a d c i j h : ℕ}
variable {b q acc : ℕ} {s : WMI.RAM.State b}

def stripDone (k i x _y : ℕ) := if x < i then k else 0
def panelDone (k i a j x y : ℕ) :=
  if x < i ∨ (i ≤ x ∧ x < i+a ∧ y < j) then k else 0
def prefixDone (k i a j c h x y : ℕ) :=
  if i ≤ x ∧ x < i+a ∧ j ≤ y ∧ y < j+c then h else panelDone k i a j x y

theorem panel_initial : panelDone k i a 0=stripDone k i := by
  funext x y
  simp [panelDone,stripDone]

theorem panel_complete (hw : y < w) : panelDone k i a w x y=stripDone k (i+a) x y := by
  unfold panelDone stripDone
  split_ifs <;> omega

theorem prefix_initial : prefixDone k i a j c 0=panelDone k i a j := by
  funext x y
  unfold prefixDone panelDone
  split_ifs <;> omega

theorem prefix_complete : prefixDone k i a j c k=panelDone k i a (j+c) := by
  funext x y
  unfold prefixDone panelDone
  split_ifs <;> omega

def Accum (enc : F ≃ Fin q) (s : WMI.RAM.State b) (acc : ℕ)
    (A : (lane : Fin b) → Matrix (Fin p) (Fin k) F)
    (B : (lane : Fin b) → Matrix (Fin k) (Fin w) F) (progress : ℕ → ℕ → ℕ) :=
  ∀ l : Fin b, Call.RowsAt enc s l acc (w*q)
    (fun r z => productPrefix (A l) (B l) (progress r.val z.val) r z)

omit [Field F] in
theorem lane_unchanged (enc : F ≃ Fin q) {t : WMI.RAM.State b}
    {p' step : ℕ} {l : Fin b} {M : Matrix (Fin p) (Fin w) F}
    (A : Call.RowsAt enc s l p' step M)
    (frm : ∀ x : Fin p, ∀ y : Fin w, ∀ j : Fin q,
      t.mem (WMI.RAM.word b (p'+x.val*step+y.val*q+j.val))=
        s.mem (WMI.RAM.word b (p'+x.val*step+y.val*q+j.val))) :
    Call.RowsAt enc t l p' step M := by
  intro x y z
  have eq := frm x y (enc z)
  have old := A x y z
  rw [hit,RowMajor.slot_word] at old ⊢
  rw [eq]
  exact old

end WMI.Packed.Tile
