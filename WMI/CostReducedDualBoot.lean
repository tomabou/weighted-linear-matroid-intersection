import WMI.CostReducedPlanes
import WMI.CostReducedPosition
import WMI.PivotTwinDualEnter

/-! The compact primal baseline stays at canonical column order. Native
identity tapes and lane metadata give the actual dual-entry interface. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.PivotCache WMI.Packed
open WMI.PivotCache.TwinDual WMI.PivotCache.TwinDual.PlaceFixed
noncomputable section

variable {F : Type} [Field F] {q b r k g h : ℕ} {s t : State b} {e : F ≃ Fin q}
variable {η : ℝ} {T : Twin.Engines e η g h} {B : Twin.Book F r k} {hb : 1≤b}

def identityOrder (r k : ℕ) : Bool → Fin (Seed.cols r k) ≃ Fin (Seed.cols r k) :=
  fun _ => Equiv.refl _

def stageLane : List Op := [.lit 246 0,.lit 247 1]
def dualSetup : Cmd := .seq (IdMap.init false) (.seq (IdMap.init true) (block stageLane))

theorem refl_cache (C : Cache F r (Seed.cols r k)) :
    CrossBlock.permute (Equiv.refl _) C=C := by
  cases C with
  | mk base history =>
    simp [CrossBlock.permute,CrossBlock.pull]
    ext i j
    rfl

theorem dual_bare (H : CanonicalPlanes e B s hb g h)
    (R : Room T (Cold.Enter.layout T r k 0 (identityOrder r k)) 0 b) :
    ∃ t cnt, Exec dualSetup s cnt t ∧ cnt≤96+12*Seed.cols r k ∧
      Cold.Enter.Bare T B t 0 hb (identityOrder r k) ∧
      t.reg 247=word b 1 ∧ t.reg 246=word b 0 ∧
      (∀ z : Word b, z.val<SlotsInit.stop r k ∨ Bank.ptr g k≤z.val → t.mem z=s.mem z) ∧
      (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  have cap : Bank.ptr g k≤2^b := (R.bankOrder false).trans ((R.bankStop false).trans R.fit)
  have room (x : Bool) : lowMap r k x+Seed.cols r k≤2^b :=
    (R.mapHi x).trans cap
  have input : Seed.cols r k<2^b := by
    have M := R.mapHi false
    change lowMap r k false+Seed.cols r k≤Bank.ptr g k at M
    have low := R.mapLow false
    change SlotsInit.stop r k≤lowMap r k false at low
    have pos := R.old.pos
    have col : 0<Seed.cols r k := by unfold Seed.cols;omega
    unfold SlotsInit.stop at low
    omega
  have lift (x : Bool) : SlotsInit.stop r k≤lowMap r k x := R.mapLow x
  have hi (x : Bool) : lowMap r k x+Seed.cols r k≤Bank.ptr g k := R.mapHi x
  have one : 1 < SlotsInit.stop r k := R.old.header.trans_le (Nat.le_add_right _ _)
  obtain ⟨v,j,E,J,P,M⟩ := IdMap.execute (x:=false) H.rows H.cols (room false) input
  have lo (z : Word b) (h : z.val<SlotsInit.stop r k) : v.mem z=s.mem z :=
    M _ (.inl (h.trans_le (lift false)))
  have L : 1<2^b := Nat.lt_of_lt_of_le one ((lift false).trans ((Nat.le_add_right _ _).trans (room false)))
  obtain ⟨w,l,D,K,Q,N⟩ := IdMap.execute (x:=true)
    ((lo (word b 0) (by rw [word_exact (by omega)];omega)).trans H.rows)
    ((lo (word b 1) (by rw [word_exact L];exact one)).trans H.cols) (room true) input
  let t := execute stageLane w
  have frame (z : Word b) (h : z.val<SlotsInit.stop r k ∨ Bank.ptr g k≤z.val) :
      t.mem z=s.mem z := by
    change w.mem z=s.mem z
    rw [N _ (h.imp (fun h=>h.trans_le (lift true)) (fun h=>(hi true).trans h)),
      M _ (h.imp (fun h=>h.trans_le (lift false)) (fun h=>(hi false).trans h))]
  have image : ∀ x, Position.Image t (lowMap r k x) (Equiv.refl (Fin (Seed.cols r k))) := by
    intro x
    cases x
    · apply P.frame
      intro z _ h
      change w.mem z=v.mem z
      apply N _ (.inl (h.trans_le ?_))
      simp only [lowMap,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero]
      omega
    · exact Q.frame (fun _ _ _=>rfl)
  have Z : Cold.Enter.Bare T B t 0 hb (identityOrder r k) := by
    refine ⟨R,?_,?_,?_,?_,image,H.eval⟩
    · rw [frame _ (.inl (by rw [word_exact (by omega)];omega))]
      exact H.rows
    · unfold Bank.Header at *
      rw [frame _ (.inl (by rw [word_exact L];exact one))]
      exact H.cols
    · intro x
      rw [identityOrder,refl_cache]
      exact (H.planes x).frame (fun z lo _ => frame _ (.inr ((T.low x k).trans lo)))
    · intro x
      apply Twin.tag_frame (H.labels x)
      intro z _ h
      have bound := (SlotsInit.bounds x r k).2
      unfold SlotsInit.inv at h
      exact frame _ (.inl (by omega))
  have save (p : Reg) (h₀ : p=190 ∨ p=191 ∨ p=192) : t.reg p=s.reg p := by
    change (execute stageLane w).reg p=s.reg p
    rw [Rows.saved (block_exec stageLane w) _ (by rcases h₀ with rfl|rfl|rfl <;> rfl),
      Rows.saved D _ (by rcases h₀ with rfl|rfl|rfl <;> rfl),
      Rows.saved E _ (by rcases h₀ with rfl|rfl|rfl <;> rfl)]
  exact ⟨t,j+(l+2),.seq E (.seq D (block_exec _ _)),by omega,Z,rfl,rfl,frame,
    save _ (by simp),save _ (by simp),save _ (by simp)⟩

end
end WMI.Cost.WideOuter.Reduced
