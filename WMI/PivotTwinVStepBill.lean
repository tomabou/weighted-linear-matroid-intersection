import WMI.PivotTwinVPeriod
import WMI.PivotTwinDualStepBill

/-! A same-price Step can accept several located paths before exhaustion.
Join the chronological replay *before* dividing by the block capacity.
The extra Vᵀ time remains actual, without resetting either counter. -/
namespace WMI.PivotCache.TwinDual.VBank
open WMI.RAM WMI.Cost WMI.GX WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines Book)
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B T V : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {as : List (Table.Move (Fin r) L)} {cs : List (Table.Move R (Fin r))}

structure Chunk (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) (H : ℕ) (B T : Book F r n) where
  left : List (Table.Move (Fin r) L)
  right : List (Table.Move R (Fin r))
  base : ℕ
  extra : ℕ
  receipt : Replay P σ τ (Z P r n H perm) H 8 B left right T base
  paidExtra : extra≤left.length*upkeep P r n

inductive Chunks (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) (H : ℕ) : Book F r n → Book F r n →
      List (Table.Move (Fin r) L) → List (Table.Move R (Fin r)) → ℕ → ℕ → Prop where
  | nil (B : Book F r n) : Chunks P σ τ perm H B B [] [] 0 0
  | cons {B T V : Book F r n} {as : List (Table.Move (Fin r) L)}
      {cs : List (Table.Move R (Fin r))} {ops count : ℕ} (A : Chunk P σ τ perm H B T)
      (tail : Chunks P σ τ perm H T V as cs ops count) :
      Chunks P σ τ perm H B V (A.left++as) (A.right++cs) (A.base+A.extra+ops) (count+1)

theorem Chunks.shared {ops count : ℕ} (C : Chunks P σ τ perm H B V as cs ops count) :
    ∃ base extra, Replay P σ τ (Z P r n H perm) H 8 B as cs V base ∧
      base+extra+count=ops+1 ∧ extra≤as.length*upkeep P r n := by
  induction C with
  | nil => exact ⟨1,0,.done _,rfl,by simp⟩
  | cons A tail ih =>
    obtain ⟨k,ex,K,old,pay⟩ := ih
    obtain ⟨i,I,new⟩ := A.receipt.append K
    refine ⟨i,A.extra+ex,I,by omega,?_⟩
    rw [List.length_append,Nat.add_mul]
    exact Nat.add_le_add A.paidExtra pay

theorem Chunks.closed_bill {ops count m : ℕ}
    (C : Chunks P σ τ perm H B V as cs ops count)
    (hr : 0<r) (empty : B.Empty) (close : ((m+2:ℕ):ℝ)≤boundaryFee P r n H 8) :
    ((ops+m+2:ℕ):ℝ)≤(count:ℝ)+(as.length:ℝ)*(unit P r n H 8+upkeep P r n)+
      (as.length/blockSize r:ℕ)*(dues P r n H false+dues P r n H true)+boundaryFee P r n H 8 := by
  obtain ⟨j,ex,J,h,paid⟩ := C.shared
  have z₀ : liveCount B false=0 := empty false
  have z₁ : liveCount B true=0 := empty true
  have bill := J.quotient hr (Book.clean empty)
  simp only [z₀,z₁,Nat.zero_add] at bill
  have eq : (j:ℝ)+ex+count=ops+1 := by exact_mod_cast h
  have ef : (ex:ℝ)≤(as.length:ℝ)*upkeep P r n := by exact_mod_cast paid
  push_cast at close ⊢
  linarith only [bill,eq,ef,close]

theorem Chunks.close_exec {ops count : ℕ}
    (C : Chunks P σ τ perm H B V as cs ops count) (I : Live P V s H hb perm)
    (width : P.Fits n b) (sl : V.slack) (empty : B.Empty) (text : (boundary P 8).span<2^b) :
    ∃ t k, Exec (boundary P 8) s k t ∧ RAM.run (compile (boundary P 8)) (k+1) (word b 0) s=some t ∧
      Live P V.clear t H hb perm ∧ V.clear.Empty ∧ Untouched P (Z P r n H perm) H s t ∧
      Bank.Controls s t ∧
      ((ops+k+2:ℕ):ℝ)≤(count:ℝ)+(as.length:ℝ)*(unit P r n H 8+upkeep P r n)+
        (as.length/blockSize r:ℕ)*(dues P r n H false+dues P r n H true)+boundaryFee P r n H 8 := by
  obtain ⟨t,k,E,R,B,Q,V,fr,kr⟩ := boundary_exec I.axes width sl (PlaceFixed.key_slot P perm) text
  exact ⟨t,k,E,R,initial Q V,V,fr,kr,C.closed_bill I.axes.room.old.pos empty B⟩

end WMI.PivotCache.TwinDual.VBank
