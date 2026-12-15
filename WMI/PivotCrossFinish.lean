import WMI.PivotPanelKernel
import WMI.PivotIndexRect

/-! # Numerical correction of one local crossing rectangle

Repeating a source row is permitted (chronological queries can repeat).
Missing tail columns are fixed field zero. This specification never
copies a corrected global dictionary or assumes a materialized graph.
-/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.PivotCache.PlaneFlush WMI.PivotCache.PlaneRect
variable {F : Type} [Field F] {b q r n rows p L k : ℕ} {e : F ≃ Fin q}
  {s t v : State b} {C : Cache F r n}

def pull (R : Fin rows → Fin r) (S : Fin k → Option (Fin n)) (C : Cache F r n) : Cache F rows k :=
  ⟨Matrix.of fun i j => (S j).elim 0 (C.base (R i)),
    C.history.map fun x => ⟨x.u ∘ R, fun j => (S j).elim 0 x.v⟩⟩

@[simp] theorem pull_length (R : Fin rows → Fin r) (S : Fin k → Option (Fin n)) :
    (pull R S C).history.length=C.history.length := by simp [pull]

theorem pull_eval (R : Fin rows → Fin r) (S : Fin k → Option (Fin n))
    (i : Fin rows) (j : Fin k) :
    (pull R S C).eval i j = (S j).elim 0 (C.eval (R i)) := by
  unfold Cache.eval
  simp only [pull,Matrix.of_apply,List.map_map,Outer.term]
  cases hj : S j
  · simp [Function.comp_def,hj]
  · simp [Function.comp_def,hj]

theorem pull_left (R : Fin rows → Fin r) (S : Fin k → Option (Fin n))
    (i : Fin rows) (j : Fin (pull R S C).history.length) :
    (pull R S C).left i j=C.left (R i) (Fin.cast (pull_length R S) j) := by
  simp [Cache.left,pull,Matrix.of_apply,Fin.cast]
  rfl

theorem pull_right (R : Fin rows → Fin r) (S : Fin k → Option (Fin n))
    (i : Fin (pull R S C).history.length) (j : Fin k) :
    (pull R S C).right i j=(S j).elim 0 (C.right (Fin.cast (pull_length R S) i)) := by
  simp [Cache.right,pull,Fin.cast]
  rfl

private theorem packetCover {L p : ℕ} (hL : 0<L) (j : Fin (p*L)) : j.val/L<p :=
  (Nat.div_lt_iff_lt_mul hL).mpr j.isLt

/-- Weighted levels use the same multiplication engine and patch as a
flush; only the local rectangular input and output are touched.
This theorem starts at **uncorrected packed baseline and factors**. -/
theorem finish {D : Cache F rows (p*L)} {off : Word b} {dst scratch ds lease X Y ptr step : ℕ}
    {inner : Cmd} {ticks : ℕ} (run : Exec inner s ticks t)
    (hL : 0<L) (hb : L≤b)
    (stride : p*q≤ds) (sep : dst+rows*ds≤scratch) (hs : scratch+q≤off.val)
    (A : PanelKernel.Patch s dst scratch rows p ds)
    (base : StateOf e D s hL hb dst ds 0)
    (first : ∀ lane : Fin b, lane.val<L → Call.InMatrix e s off lane X D.left)
    (second : ∀ lane : Fin b, lane.val<L → Call.InMatrix e s off lane Y
      (MatrixTape.slice p D.right 0 L lane))
    (result : Call.Product e s t off lease X Y rows D.history.length p ptr step) :
    ∃ u, Exec (.seq inner (afterProduct e)) s (ticks+(2+rectCost q rows p)) u ∧
      PanelKernel.Frame s u off.val lease dst ds rows scratch q ∧
      ∀ i j, Enc (Image.codec e) u (word b (dst+i.val*ds+(j.val/L)*q))
        (lane j hL hb) (D.eval i j) := by
  have A' : PanelKernel.Patch s (dst+0*q) scratch rows p ds := by simpa using A
  have hs' : dst+0*q+rows*ds≤scratch := by simpa using sep
  obtain ⟨u,he,fr,out⟩ := PanelKernel.append (done:=0) (packets:=p) run hL hb
    (packetCover hL) stride (by omega) hs' hs A' base first (by simpa using second) result
  exact ⟨u,he,fr,fun i j => by simpa [StateOf,packetCover hL j] using out i j⟩

/-- Mapping the local quotient/remainder back to a stripe selector is
exact, including a partially occupied last packet. -/
theorem in_packet {D : Cache F rows (p*L)} {dst ds : ℕ}
    {hL : 0<L} {hb : L≤b}
    (o : ∀ (i : Fin rows) (j : Fin (p*L)), Enc (Image.codec e) t
      (word b (dst+i.val*ds+(j.val/L)*q)) (lane j hL hb) (D.eval i j))
    (i : Fin rows) (z : Fin p) (j : Fin b) (hj : j.val<L) :
    Enc (Image.codec e) t (word b (dst+i.val*ds+z.val*q)) j
      (D.eval i ⟨z.val*L+j.val,Address.digit_lt z.isLt hj⟩) := by
  let w : Fin (p*L) := ⟨z.val*L+j.val,Address.digit_lt z.isLt hj⟩
  have he : w.val/L=z.val ∧ w.val%L=j.val := by
    change (z.val*L+j.val)/L=z.val ∧ (z.val*L+j.val)%L=j.val
    rw [Nat.mul_comm z.val L,Nat.mul_add_div hL,Nat.div_eq_of_lt hj,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
    exact ⟨rfl,rfl⟩
  have hl : lane w hL hb=j := Fin.ext he.2
  have out := o i w
  rwa [he.1,hl] at out

end WMI.PivotCache.CrossBlock

