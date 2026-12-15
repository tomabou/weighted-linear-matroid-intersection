import WMI.PivotBank
import WMI.PivotMirrorFrame

/-!
# Two-way switching between resident packed dictionaries

A suspended bank stores all thirteen live header words adjacent to its
physical arrays. The suspension invariant depends only on the named
interval, not the ambient registers or the other dictionary. In particular
resuming a bank takes a constant number of instructions independent of
the active correction count.
-/
namespace WMI.PivotCache.Bank
set_option maxRecDepth 4096
open WMI.RAM WMI.Packed WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n L u N g : ℕ} {s t : State b} {e : F ≃ Fin q}
  {C : Cache F r n} {hL : 0 < L} {hb : L ≤ b}

def top (u q r n L : ℕ) := Start.offset (Mirror.head u r) q r n L

theorem raw_le (u q r n L : ℕ) : u ≤ top u q r n L := by
  unfold top Start.offset Start.scratch Start.address Start.right Mirror.head
  omega

structure Live (e : F ≃ Fin q) (C : Cache F r n) (s : State b)
    (hL : 0 < L) (hb : L ≤ b) (u : ℕ) : Prop where
  ready : Mirror.Ready e C s hL hb u
  count : C.history.length ≤ r+1
  columns : s.reg 251 = word b n
  lanes : s.reg 252 = word b L

def Suspended (e : F ≃ Fin q) (C : Cache F r n) (s : State b) (hL : 0 < L) (hb : L ≤ b)
    (g N : ℕ) : Prop :=
  ∃ z : State b, Live e C z hL hb (raw g N) ∧ Archive z s (ptr g N) regs ∧
    ∀ a : Word b, raw g N ≤ a.val → a.val < top (raw g N) q r n L → s.mem a = z.mem a

theorem Live.frame (H : Live e C s hL hb u)
    (hr : ∀ x ∈ regs, t.reg x = s.reg x)
    (hm : ∀ a : Word b, u ≤ a.val → a.val < top u q r n L → t.mem a = s.mem a) :
    Live e C t hL hb u := by
  have W := H.ready
  have G := W.packed.anchors
  refine ⟨MirrorFrame.keepCap W H.count ?_ ?_
    ((hr _ (by unfold regs;decide)).trans W.packed.active), H.count,
    (hr _ (by unfold regs;decide)).trans H.columns,(hr _ (by unfold regs;decide)).trans H.lanes⟩
  · intro a ha
    have h₀ := W.packed.room.rightFit
    change MirrorFrame.low u q r n L C.history.length ≤
      Start.address (Mirror.head u r) q r n at h₀
    have h₁ := Mirror.table_end u q r n L
    have h₂ : u ≤ Start.address (Mirror.head u r) q r n := by
      unfold Start.address Start.right Mirror.head; omega
    have h₃ : Start.address (Mirror.head u r) q r n ≤ Start.scratch (Mirror.head u r) q r n L :=
      Nat.le_add_right _ _
    have h₄ : Start.scratch (Mirror.head u r) q r n L ≤ Mirror.table u q r n L := by
      unfold Mirror.table; omega
    exact hm a (by omega) (by unfold top; omega)
  · constructor
    all_goals
      rw [hr _ (by unfold regs; decide)]
      first | exact G.offset | exact G.left | exact G.left_stride | exact G.right |
        exact G.right_stride | exact G.dest | exact G.rows | exact G.scratch |
        exact G.dst_stride | exact G.count

theorem Suspended.frame (H : Suspended e C s hL hb g N)
    (hm : ∀ a : Word b, ptr g N ≤ a.val → a.val < top (raw g N) q r n L → t.mem a = s.mem a) :
    Suspended e C t hL hb g N := by
  obtain ⟨z,w,ha,h⟩ := H
  have h₀ := raw_le (raw g N) q r n L
  have fit := h₀.trans_lt w.ready.fit
  refine ⟨z,w,ha.frame fit.le ?_,fun a lo hi => (hm a ?_ hi).trans (h a lo hi)⟩
  · intro a lo hi
    exact hm a lo (lt_of_lt_of_le (show a.val < raw g N from hi) h₀)
  · exact (Nat.le_add_right _ _).trans lo

theorem suspend (H : Live e C s hL hb (raw g N)) (h : Header s N) :
    ∃ t, Exec (block (save g)) s (g+32) t ∧
      Load.Outside s t (ptr g N) 13 ∧ Suspended e C t hL hb g N := by
  have fit := (raw_le _ _ _ _ _).trans_lt H.ready.fit
  obtain ⟨ha,hf⟩ := save_exec h fit.le
  refine ⟨_,by rw [← (lengths g).1];exact block_exec _ _,hf,s,H,ha,?_⟩
  exact fun a lo _ => hf a (Or.inr lo)

theorem resume (H : Suspended e C s hL hb g N) (h : Header s N) :
    ∃ t, Exec (block (restore g)) s (g+32) t ∧ t.mem = s.mem ∧
      Live e C t hL hb (raw g N) ∧
      ∀ y : Reg, y ∉ regs → y ≠ 89 → y ≠ 90 → y ≠ 185 → y ≠ 203 → t.reg y = s.reg y := by
  obtain ⟨z,w,ha,hz⟩ := H
  obtain ⟨hm,hr,hf⟩ := restore_exec h ha
  exact ⟨_,by rw [← (lengths g).2];exact block_exec _ _,hm,w.frame hr
    (fun a lo hi => (congrFun hm a).trans (hz a lo hi)),hf⟩

end WMI.PivotCache.Bank
