import WMI.GXSelectorLoop
import WMI.PivotBankPivot

/-!
# The fixed four-bank activation program

Registers 100 through 104 are persistent controls used by the
dictionary machinery. This wrapper actually saves and restores them;
it also leaves r141 and every register above it untouched. The four
streams need no merging; consuming them in bank order recovers the
entire physically ordered wave.
-/
namespace WMI.GX.Net.Physical.Book.Select
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Packed.Rows WMI.Search.Lanes Lane Lane.Stream
open WMI.PivotCache.Bank

variable {E K : Type} {r b : ℕ} {g : Book E K r b} {s t z : State b} {a : Bank}

def saveHeader : List Op :=
  [.mov 90 100,.mov 91 101,.mov 92 102,.mov 93 103,.mov 94 104,.lit 138 0]
def restoreHeader : List Op :=
  [.mov 100 90,.mov 101 91,.mov 102 92,.mov 103 93,.mov 104 94]

def program := Cmd.seq (block saveHeader) (.seq (code banks) (block restoreHeader))

theorem Header.saved (h : Header g s) : Header g (execute saveHeader s) := by
  refine ⟨h.big,h.stride,?_,?_,?_,h.width,h.bits,h.time⟩
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> exact h.data _
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> exact h.start _
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> exact h.count _

theorem Header.restored (h : Header g s) : Header g (execute restoreHeader s) := by
  refine ⟨h.big,h.stride,?_,?_,?_,h.width,h.bits,h.time⟩
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> exact h.data _
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> exact h.start _
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> exact h.count _

theorem protectedReg (h : Stable (execute saveHeader s) t) (u : Reg)
    (hu : 138 < u.val ∨ 17 < u.val ∧ u.val < 90 ∨ u.val = 99) :
    (execute restoreHeader t).reg u = s.reg u := by
  have ne (j : Reg) (hj : 90 ≤ j.val ∧ j.val ≤ 138 ∧ j.val ≠ 99) : u ≠ j := by
    rintro rfl;omega
  have h₀ : saves u (block saveHeader) = true := by
    simp [saves,silent,block,saveHeader,ne 90 (by decide),ne 91 (by decide),ne 92 (by decide),
      ne 93 (by decide),ne 94 (by decide),ne 138 (by decide)]
  have h₁ : saves u (block restoreHeader) = true := by
    simp [saves,silent,block,restoreHeader,ne 100 (by decide),ne 101 (by decide),
      ne 102 (by decide),ne 103 (by decide),ne 104 (by decide)]
  exact (saved (block_exec _ _) _ h₁).trans
    ((h.2 u (by omega) (by omega)).trans (saved (block_exec _ _) _ h₀))

theorem committed (h : Stable (execute saveHeader s) t) : Controls s (execute restoreHeader t) := by
  intro u hu
  simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|h'
  · exact h.2 90 (by decide) (by decide)
  · exact h.2 91 (by decide) (by decide)
  · exact h.2 92 (by decide) (by decide)
  · exact h.2 93 (by decide) (by decide)
  · exact h.2 94 (by decide) (by decide)
  · apply protectedReg h
    rcases h' with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem restored (a : Bank) (s : State b) : Keeps g a s (execute restoreHeader s) := by
  refine ⟨fun _ _ => rfl,?_⟩
  rcases a with ⟨i,j⟩;cases i <;> cases j <;> rfl

variable [DecidableEq E] {m : Wave.Mark (V E r)}

def ticks (n r b hits : ℕ) :=
  (11*planes r+26)*(2*(packets r b + packets n b)) + 99 + Front.Emit.unit b*hits

theorem bill (g : Book E K r b) (m : Wave.Mark (V E r)) :
    ticks g.labels.length r b (Wave.front (order g.left g.right g.labels) m).length =
      saveHeader.length + (price g banks m + restoreHeader.length) := by
  rw [by_size,packets_sum,active,show banks.length = 4 from rfl,
    show saveHeader.length = 6 from rfl,show restoreHeader.length = 5 from rfl,ticks]
  omega

structure Report (g : Book E K r b) (s t : State b) (m : Wave.Mark (V E r)) : Prop where
  core : Core g t m
  controls : Controls s t
  outside : ∀ j : Reg, 138 < j.val ∨ 17 < j.val ∧ j.val < 90 ∨ j.val = 99 → t.reg j = s.reg j
  posts : ∀ a, Issued g a t m
  hit : t.reg 138 ≠ word b 0 ↔ Wave.front (order g.left g.right g.labels) m ≠ []
  frame : ∀ x : Word b, x.val < g.time+planes r ∨ g.limit ≤ x.val → t.mem x = s.mem x

theorem run (h : Core g s m) (live : ∀ a, g.Live a s m.closed) :
    ∃ t, Exec program s
      (ticks g.labels.length r b (Wave.front (order g.left g.right g.labels) m).length) t ∧
      Report g s t m := by
  let u := execute saveHeader s
  have hu : Core g u m := ⟨h.fits,h.header.saved,h.dist,h.clock⟩
  obtain ⟨v,e,out⟩ := schedule hu (by decide : banks.Nodup) (fun a _ => live a)
  refine ⟨execute restoreHeader v,?_,⟨⟨h.fits,out.core.header.restored,out.core.dist,out.core.clock⟩,
    committed out.stable,protectedReg out.stable,?_,?_,?_⟩⟩
  · rw [bill]
    exact .seq (block_exec _ _) (.seq e (block_exec _ _))
  · intro a
    exact (out.posts a (all_banks a)).keep h.fits (restored _ _)
  · change v.reg 138 ≠ _ ↔ _
    rw [out.hit,active,show u.reg 138 = word b 0 from rfl]
    simp
  · intro x hx
    exact out.frame x (by
      intro a _
      have h₁ := g.work_lower a
      have h₂ := g.top a
      unfold memory
      omega)

end WMI.GX.Net.Physical.Book.Select
