import WMI.PivotReverseMirrorQueue
import WMI.PivotTwinDualStepBill

/-! Append the physically metered epoch chunks before forming the
division by buffer capacity. The right mirror and ordinary numerical
dictionaries share the same actual eager reset events across the
entire Step, even when many distinct successful search calls occur. -/
namespace WMI.PivotCache.ReverseMirror.Place
open WMI.RAM WMI.Cost WMI.GX WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines Book)
open WMI.PivotCache.TwinDual
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
variable {F : Type} [Field F] {q r n H g h : ℕ}
  {e : F ≃ Fin q} {B T V : Book F r n} {η : ℝ}
  {P : Engines e η g h}
  {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {as : List (Table.Move (Fin r) L)} {cs : List (Table.Move R (Fin r))}

structure Chunk (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) (H : ℕ) (B T : Book F r n) where
  left : List (Table.Move (Fin r) L)
  right : List (Table.Move R (Fin r))
  base : ℕ
  extra : ℕ
  mirror : ℕ
  count : ℕ
  receipt : Replay P σ τ (VBank.Z P r n H perm) H 8 B left right T base
  paidExtra : extra≤left.length*VBank.upkeep P r n
  counter : Bank.Counter (blockSize r) (liveCount B true+left.length) count (liveCount T true)
  paidMirror : mirror≤left.length*syncFee P r+count*rebuildFee q h r (cols r n) H

inductive Chunks (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) (H : ℕ) : Book F r n → Book F r n →
      List (Table.Move (Fin r) L) → List (Table.Move R (Fin r)) → ℕ → ℕ → Prop where
  | nil (B : Book F r n) : Chunks P σ τ perm H B B [] [] 0 0
  | cons {B T V : Book F r n} {as : List (Table.Move (Fin r) L)}
      {cs : List (Table.Move R (Fin r))} {ops count : ℕ} (A : Chunk P σ τ perm H B T)
      (tail : Chunks P σ τ perm H T V as cs ops count) :
      Chunks P σ τ perm H B V (A.left++as) (A.right++cs) (A.base+A.extra+A.mirror+ops) (count+1)

private theorem end_slack {clock : ℕ}
    (G : Replay P σ τ (VBank.Z P r n H perm) H 8 B as cs T clock)
    (hr : 0<r) (sl : B.slack) : T.slack := by
  obtain ⟨_,_,L,R,_⟩ := G.bill hr sl
  intro x
  cases x
  · exact L.rem_lt
  · exact R.rem_lt

theorem Chunks.shared {ops count : ℕ} (C : Chunks P σ τ perm H B V as cs ops count) (hr : 0<r) (sl : B.slack) :
    ∃ base extra mirror f, Replay P σ τ (VBank.Z P r n H perm) H 8 B as cs V base ∧
      base+extra+mirror+count=ops+1 ∧ extra≤as.length*VBank.upkeep P r n ∧
      Bank.Counter (blockSize r) (liveCount B true+as.length) f (liveCount V true) ∧
      mirror≤as.length*syncFee P r+f*rebuildFee q h r (cols r n) H := by
  induction C with
  | nil => exact ⟨1,0,0,0,.done _,rfl,by simp,⟨sl true,by simp⟩,by simp⟩
  | cons A tail ih =>
    have s := end_slack A.receipt hr sl
    obtain ⟨j,ex,m,f,K,old,pay,eq,cost⟩ := ih s
    obtain ⟨i,I,new⟩ := A.receipt.append K
    refine ⟨i,A.extra+ex,A.mirror+m,A.count+f,I,by omega,?_,?_,?_⟩
    · rw [List.length_append,Nat.add_mul]
      exact Nat.add_le_add A.paidExtra pay
    · refine ⟨eq.rem_lt,?_⟩
      have h₀ := A.counter.exact_count
      have h₁ := eq.exact_count
      rw [List.length_append,Nat.add_mul]
      omega
    · rw [List.length_append,Nat.add_mul,Nat.add_mul]
      exact (Nat.add_le_add A.paidMirror cost).trans (by omega)

theorem Chunks.closed_bill {ops count m : ℕ}
    (C : Chunks P σ τ perm H B V as cs ops count)
    (hr : 0<r) (empty : B.Empty) (close : ((m+2:ℕ):ℝ)≤boundaryFee P r n H 8) :
    ((ops+m+2:ℕ):ℝ)≤(count:ℝ)+(as.length:ℝ)*(TwinDual.unit P r n H 8+VBank.upkeep P r n+syncFee P r)+
      (as.length/blockSize r:ℕ)*(dues P r n H false+dues P r n H true+
        rebuildFee q h r (cols r n) H)+boundaryFee P r n H 8 := by
  obtain ⟨j,ex,mr,f,J,hj,paid,ctr,bmr⟩ := C.shared hr (Book.clean empty)
  have z₀ : liveCount B false=0 := empty false
  have z₁ : liveCount B true=0 := empty true
  have bill := J.quotient hr (Book.clean empty)
  simp only [z₀,z₁,Nat.zero_add] at bill
  have div := ctr.div
  rw [z₁,Nat.zero_add] at div
  rw [←div] at bmr
  have eq : (j:ℝ)+ex+mr+count=ops+1 := by exact_mod_cast hj
  have ef : (ex:ℝ)≤(as.length:ℝ)*VBank.upkeep P r n := by exact_mod_cast paid
  have mf : (mr:ℝ)≤(as.length:ℝ)*syncFee P r+
     ((as.length/blockSize r:ℕ):ℝ)*rebuildFee q h r (cols r n) H := by exact_mod_cast bmr
  push_cast at close ⊢
  nlinarith only [bill,eq,ef,mf,close]

end WMI.PivotCache.ReverseMirror.Place
