import WMI.TensorSchurLower
import WMI.CostProfileSchur

/-! Restore all genuine residual placement addresses after scalar elimination
and coefficient work. The parent metadata is read again, not guessed or
kept in a register across calls which reuse the same registers. -/
namespace WMI.TensorPrune.SchurRestore
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge WMI.Cost.ProfileDriver
open WMI.TensorPrune.Order WMI.TensorPrune.GatherSetup WMI.TensorPrune.AugmentBridge
variable {F : Type} [Field F] {b q H i h src bits p0 p d : ℕ} {g : Layout} {s : State b}

def command (e : F ≃ Fin q) : Cmd :=
  Cmd.seq (SchurCoeffBridge.command e) (block (residualOps q))

theorem for_selection {n p : ℕ} {S : Finset (Fin n)}
    (T : OrderedTape s p S) {j : Fin n} (h : j∈S) :
    j∈Set.range (GatherBridge.selection T) := by
  have hm := (T.represents j.val).mpr ⟨j,h,rfl⟩
  obtain ⟨i,hi⟩ := List.get_of_mem hm
  exact ⟨i,Fin.ext hi⟩

theorem restored (e : F ≃ Fin q) {W : Word b → Prop} {w k : ℕ}
    (C : AnyAllocation e g b bits p0 H) (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (cur : Cursor s i (h+1) (p+1) (d+1) 1) (hdr : Header g s)
    (parent : s.mem (word b (g.ptr i))=word b src)
    (slots : g.slots=2^H+1)
    (A : Pointers s q w (2^h) k) (T : ROM e s w (2^h) k)
    (M : Matrix (Fin (2*2^h)) (Fin k) F) (J : Gauss.Square F k)
    (data : SelectLoop.Read e s (geo q w (2^h) k) M.row)
    (inv : GaussImage.Holds e s (augmentedAt q w (2^h) k) 1 J)
    (hm : 2^h<2^b) (hk : k<2^b)
    (fit : SchurCoeffBridge.targetAt q w (2^h) k+(2^h)*k≤2^b)
    (hMeta : g.ptr i<SchurCoeffBridge.targetAt q w (2^h) k) :
    ∃ t, Exec (command e) s (SchurCoeffBridge.ticks (2^h) k+21) t ∧
      Broadcast.Raw e t (SchurCoeffBridge.targetAt q w (2^h) k) (SchurLower.bottom M*J) ∧
      Header g t ∧ Cursor t i (h+1) (p+1) (d+1) 1 ∧ Addresses t g q H i h src ∧
      t.reg 163=s.reg 163 ∧ Row.Frame s t (SchurCoeffBridge.targetAt q w (2^h) k) ((2^h)*k) := by
  obtain ⟨u,he,img,fr,keep⟩ := SchurLower.exec e A T M J data inv hm hk fit
  have ph : g.ptr i<2^b := hMeta.trans_le (Nat.le_trans (Nat.le_add_right _ _) fit)
  have pu : u.mem (word b (g.ptr i))=word b src := by
    rw [fr _ (.inl (by rwa [word_exact ph]))]
    exact parent
  have H : Header g u := by
    constructor <;> first
    | exact (keep _ (by decide)).trans hdr.metadata
    | exact (keep _ (by decide)).trans hdr.tapes
    | exact (keep _ (by decide)).trans hdr.slots
    | exact (keep _ (by decide)).trans hdr.packets
    | exact (keep _ (by decide)).trans hdr.lanes
    | exact (keep _ (by decide)).trans hdr.width
    | exact (keep _ (by decide)).trans hdr.mask
    | exact (keep _ (by decide)).trans hdr.half
  have Q : Cursor u i (h+1) (p+1) (d+1) 1 := by
    constructor <;> first
    | exact (keep _ (by decide)).trans cur.node
    | exact (keep _ (by decide)).trans cur.rank
    | exact (keep _ (by decide)).trans cur.top
    | exact (keep _ (by decide)).trans cur.depth
    | exact (keep _ (by decide)).trans cur.run
    | exact (keep _ (by decide)).trans cur.mode
    | exact (keep _ (by decide)).trans cur.one
  obtain ⟨ht,addrs,ct,hd,tm⟩ := residual_place C V Q H pu slots
  refine ⟨_,.seq he ht,?_,hd,ct,addrs,?_,?_⟩
  · intro i j
    rw [tm]
    exact img i j
  · exact keep 163 (.inr (by decide))
  · intro a ha
    rw [tm]
    exact fr a ha

end WMI.TensorPrune.SchurRestore
