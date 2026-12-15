import WMI.PivotTwinDualBoundary

/-! Consecutive accepted epochs in a Step share the correction counters.
When concatenating their receipts, subtract only the terminal queue
test between lists; charge those tests separately for the real period
code. The unconditional two-bank refresh is then billed exactly once. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Cost WMI.GX
open WMI.PivotCache.Twin (Engines Book)
variable {F : Type} [Field F] {b q r n H g h d : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B T V : Book F r n} {η : ℝ}
  {P : Engines e η g h} {Z : Layout r n}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {as bs : List (Table.Move (Fin r) L)} {cs ds : List (Table.Move R (Fin r))}

theorem Replay.append {i j : ℕ}
    (X : Replay P σ τ Z H d B as cs T i) (Y : Replay P σ τ Z H d T bs ds V j) :
    ∃ k, Replay P σ τ Z H d B (as++bs) (cs++ds) V k ∧ k+1=i+j := by
  induction X with
  | done => exact ⟨j,Y,by omega⟩
  | more l r sl p₀ p₁ tail ih =>
    obtain ⟨k,R,h⟩ := ih Y
    exact ⟨_,.more l r sl p₀ p₁ R,by omega⟩

structure Chunk (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (Z : Layout r n) (H d : ℕ) (B T : Book F r n) where
  left : List (Table.Move (Fin r) L)
  right : List (Table.Move R (Fin r))
  clocks : ℕ
  receipt : Replay P σ τ Z H d B left right T clocks

inductive Chunks (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (Z : Layout r n) (H d : ℕ) : Book F r n → Book F r n →
      List (Table.Move (Fin r) L) → List (Table.Move R (Fin r)) → ℕ → ℕ → Prop where
  | nil (B : Book F r n) : Chunks P σ τ Z H d B B [] [] 0 0
  | cons {B T V : Book F r n} {as : List (Table.Move (Fin r) L)}
      {cs : List (Table.Move R (Fin r))} {ops count : ℕ} (A : Chunk P σ τ Z H d B T)
      (tail : Chunks P σ τ Z H d T V as cs ops count) :
      Chunks P σ τ Z H d B V (A.left++as) (A.right++cs) (A.clocks+ops) (count+1)

theorem Chunks.shared {ops count : ℕ} (C : Chunks P σ τ Z H d B V as cs ops count) :
    ∃ j, Replay P σ τ Z H d B as cs V j ∧ j+count=ops+1 := by
  induction C with
  | nil => exact ⟨1,.done _,rfl⟩
  | cons A tail ih =>
    obtain ⟨k,K,old⟩ := ih
    obtain ⟨i,I,new⟩ := A.receipt.append K
    exact ⟨i,I,by omega⟩

/-- Includes the two partial-buffer forces; no extra factor equal to
the number of accepted epochs appears on the transpose-refresh term. -/
theorem Chunks.closed_bill {ops count m : ℕ} {cmd : Cmd}
    (C : Chunks P σ τ Z H d B V as cs ops count)
    (hr : 0<r) (empty : B.Empty)
    (_endRun : Exec cmd s m t) (close : ((m+2:ℕ):ℝ)≤boundaryFee P r n H d) :
    ((ops+m+2:ℕ):ℝ)≤
      (count:ℝ)+(as.length:ℝ)*unit P r n H d+
        (as.length/blockSize r:ℕ)*(dues P r n H false+dues P r n H true)+boundaryFee P r n H d := by
  obtain ⟨j,J,h⟩ := C.shared
  have z₀ : liveCount B false=0 := empty false
  have z₁ : liveCount B true=0 := empty true
  have bill := J.quotient hr (Book.clean empty)
  simp only [z₀,z₁,Nat.zero_add] at bill
  have eq : (j:ℝ)+count=ops+1 := by exact_mod_cast h
  push_cast at close ⊢
  linarith only [bill,eq,close]

theorem Chunks.close_exec {ops count : ℕ} {hb : 2^H≤b}
    (C : Chunks P σ τ Z H d B V as cs ops count)
    (I : Present P Z V s H hb) (width : P.Fits n b) (sl : V.slack) (empty : B.Empty)
    (addr : Z.keys=Bank.ptr d n) (text : (boundary P d).span<2^b) :
    ∃ t k, Exec (boundary P d) s k t ∧
      RAM.run (compile (boundary P d)) (k+1) (word b 0) s=some t ∧
      Present P Z V.clear t H hb ∧ V.clear.Empty ∧ Untouched P Z H s t ∧
      Bank.Controls s t ∧
      ((ops+k+2:ℕ):ℝ)≤
        (count:ℝ)+(as.length:ℝ)*unit P r n H d+
          (as.length/blockSize r:ℕ)*(dues P r n H false+dues P r n H true)+boundaryFee P r n H d := by
  obtain ⟨t,k,E,R,B,Q,V,fr,kr⟩ := boundary_exec I width sl addr text
  exact ⟨t,k,E,R,Q,V,fr,kr,C.closed_bill I.room.old.pos empty E B⟩

end WMI.PivotCache.TwinDual
