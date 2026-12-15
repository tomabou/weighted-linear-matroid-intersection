import WMI.PivotTwinBoundary
import WMI.GXInvoice

/-!
# Numerical costs across all accepted paths in one price block

`Batch` records the queue costs of the same accepted streams; a miss
contributes no move and no queue clock. Appending these *traces* keeps
both original histories. In particular, there is no extra flush between
two accepted paths. Charges for producing the stream, writing prices
and taking the outer branch are separate.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX
open WMI.GX.Net WMI.GX.Net.Priority WMI.Search WMI.Search.Cut
variable {F : Type} [Field F] {q r n g h m k u v : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {B T U : Book F r n} {P : Engines e η g h}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms ms' : List (Table.Move (Fin r) L)} {ns ns' : List (Table.Move R (Fin r))}
  {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}

theorem Replay.append (H : Replay P σ τ B ms ns T k) (Z : Replay P σ τ T ms' ns' U m) :
    ∃ j, k+m=j+1 ∧ Replay P σ τ B (ms++ms') (ns++ns') U j := by
  induction H with
  | done => exact ⟨m,by omega,Z⟩
  | more l z sl p₀ p₁ _ ih =>
    obtain ⟨j,eq,J⟩ := ih Z
    refine ⟨_,?_,.more l z sl p₀ p₁ J⟩
    omega

variable {xs ys : List (Stage.Receipt c L R)}

inductive Batch (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r)) :
    Book F r n → List (Stage.Receipt c L R) → Book F r n → ℕ → Prop
  | done (B : Book F r n) : Batch P σ τ B [] B 0
  | accepted {B T U : Book F r n} {k m : ℕ} {x : Stage.Receipt c L R} {xs : List (Stage.Receipt c L R)}
      (run : Replay P σ τ B (Stage.Receipt.left x) (Stage.Receipt.right x) T k)
      (tail : Batch P σ τ T xs U m) : Batch P σ τ B (x::xs) U (k+m)
  | miss {B T : Book F r n} {k : ℕ} {x : Stage.Receipt c L R} {xs : List (Stage.Receipt c L R)} (no : ¬ ∃ e ∈ x.2.2, cost e = .win)
      (tail : Batch P σ τ B xs T k) : Batch P σ τ B (x::xs) T k

theorem Batch.append (A : Batch P σ τ B xs T k) (C : Batch P σ τ T ys U m) :
    Batch P σ τ B (xs++ys) U (k+m) := by
  induction A with
  | done => simpa using C
  | accepted he _ ih =>
    rw [List.cons_append,Nat.add_assoc]
    exact .accepted he (ih C)
  | miss no _ ih => exact .miss no (ih C)

theorem Batch.merged (A : Batch P σ τ B xs T k) :
    ∃ j, k+1 ≤ j+xs.length ∧
      Replay P σ τ B (xs.flatMap Stage.Receipt.left) (xs.flatMap Stage.Receipt.right) T j := by
  induction A with
  | done B => exact ⟨1,le_rfl,.done B⟩
  | accepted he _ ih =>
    obtain ⟨m,lt,tail⟩ := ih
    obtain ⟨j,eq,H⟩ := he.append tail
    refine ⟨j,?_,H⟩
    rw [List.length_cons];omega
  | @miss B T k x xs no _ ih =>
    obtain ⟨j,lt,tail⟩ := ih
    have failed : x.2.2.any (fun e => cost e == .win) = false := by simpa using no
    refine ⟨j,by rw [List.length_cons];omega,?_⟩
    rw [List.flatMap_cons,List.flatMap_cons]
    have l : Stage.Receipt.left x = [] := by simp [Stage.Receipt.left,failed]
    have d : Stage.Receipt.right x = [] := by simp [Stage.Receipt.right,failed]
    rw [l,d,List.nil_append,List.nil_append]
    exact tail

noncomputable def Engines.rate (P : Engines e η g h) (r n m i j : ℕ) :=
  (m:ℝ) + i*P.base r n + ((i/blockSize r+1 : ℕ):ℝ)*P.surcharge false r n +
    ((j/blockSize r+1 : ℕ):ℝ)*P.surcharge true r n

theorem Batch.charge (A : Batch P σ τ B xs T k) (empty : B.Empty)
    (hr : 0<r) (hn : r≤n) (hη : 0≤η) (endBill : (m:ℝ)≤P.double r n) :
    ((k+m:ℕ):ℝ) ≤ P.rate r n xs.length
      (xs.flatMap Stage.Receipt.left).length (xs.flatMap Stage.Receipt.right).length := by
  obtain ⟨j,lt,H⟩ := A.merged
  obtain ⟨bound,_,_,_⟩ := H.charge (Book.clean empty) hr hn hη
  rw [empty false,empty true,Nat.zero_add,Nat.zero_add] at bound
  have lt' : ((k+1:ℕ):ℝ) ≤ ((j+xs.length:ℕ):ℝ) := by exact_mod_cast lt
  unfold Engines.rate
  unfold Engines.bill at bound
  unfold Engines.double at endBill
  push_cast at lt' ⊢
  linarith only [lt',endBill,bound]

open Finset
noncomputable section

def Engines.mult (P : Engines e η g h) :=
  30 + 2*fixedOrdinary q g h + 3*fixedFull P

theorem Engines.positive (P : Engines e η g h) : 0 < P.mult := by
  have := fixedFull_pos P
  unfold Engines.mult fixedOrdinary
  positivity

def multiplier (η : ℝ) (r n : ℕ) := (r:ℝ)^η / chargedLanes r n
def workRate (N r n : ℕ) (η : ℝ) := (N:ℝ)+N*Real.sqrt r*multiplier η r n
def fullRate (N r n : ℕ) (η : ℝ) := (N:ℝ)+N*r*multiplier η r n

variable {N : ℕ}

theorem rates (P : Engines e η g h) (hr : 0 < r) (hn : r ≤ n) (wide : n ≤ N) (hη : 0 ≤ η) :
    1 ≤ P.mult*workRate N r n η ∧ P.base r n ≤ P.mult*workRate N r n η ∧
    ∀ x, P.surcharge x r n ≤ P.mult*fullRate N r n η := by
  have hp := fixedFull_pos P
  have ho : 0 ≤ fixedOrdinary q g h := by unfold fixedOrdinary;positivity
  have H : 1 ≤ (N:ℝ) := by exact_mod_cast show 1≤N from (hr.trans_le hn).trans_le wide
  have up : (n:ℝ) ≤ N := by exact_mod_cast wide
  have hm : 0 ≤ multiplier η r n := by
    have := (chargedLanes_le r n).1
    unfold multiplier;positivity
  have hx : 1 ≤ workRate N r n η := H.trans (le_add_of_nonneg_right (by positivity))
  have grow : workRate n r n η ≤ workRate N r n η := by unfold workRate;gcongr
  have grow' : fullRate n r n η ≤ fullRate N r n η := by unfold fullRate;gcongr
  have K (x : Bool) : P.unit x r n ≤ fixedOrdinary q g h * workRate N r n η :=
    (unit_ledger P x hr hη).trans (mul_le_mul_of_nonneg_left grow ho)
  have unit : 1 ≤ P.mult * workRate N r n η :=
    one_le_mul_of_one_le_of_one_le (by unfold Engines.mult;linarith) hx
  refine ⟨unit,?_,?_⟩
  · have ht := mul_nonneg hp.le (le_trans (by norm_num : (0:ℝ) ≤ 1) hx)
    unfold Engines.base Engines.mult
    linarith only [hx,ht,K false,K true]
  · intro x
    exact (surcharge_ledger P x hr hn).trans (mul_le_mul
      (by unfold Engines.mult;linarith : 3*fixedFull P ≤ P.mult) grow'
      (by change 0 ≤ fullRate n r n η; unfold fullRate;positivity) (P.positive.le))

theorem block_rate (P : Engines e η g h) (hr : 0 < r) (hn : r ≤ n) (wide : n ≤ N)
    (hη : 0 ≤ η) (m i j : ℕ) :
    P.rate r n m i j ≤ ((m + (i+j):ℕ):ℝ)*(P.mult*workRate N r n η) +
      ((i/blockSize r+j/blockSize r+2:ℕ):ℝ)*(P.mult*fullRate N r n η) := by
  obtain ⟨one,W,H⟩ := rates P hr hn wide hη
  have hm := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg m)
  have hi := mul_le_mul_of_nonneg_left W (Nat.cast_nonneg i)
  have hj := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (le_trans (by norm_num : (0:ℝ)≤1) one)
  have cf := mul_le_mul_of_nonneg_left (H false) (Nat.cast_nonneg (i/blockSize r+1))
  have ct := mul_le_mul_of_nonneg_left (H true) (Nat.cast_nonneg (j/blockSize r+1))
  unfold Engines.rate
  push_cast at cf ct ⊢
  linarith only [hm,hi,hj,cf,ct]

variable {S : Cost.Scale r N} {Y : Paths r}

/-- All paired queue instructions and both forced commits in every
Step fit the numerical share of the same scale's ledger. -/
theorem budget (P : Engines e η g h) (X : Buffers S Y) (hn : r ≤ n) (wide : n ≤ N)
    (hη : 0 ≤ η) :
    (∑ i ∈ range S.steps, P.rate r n (S.epochs i).count (X.left i) (X.right i)) ≤
      P.mult*ledger X (multiplier η r n) := by
  have up := sum_le_sum (s:=range S.steps) (fun i _ =>
    block_rate P S.rankPos hn wide hη (S.epochs i).count (X.left i) (X.right i))
  rw [sum_add_distrib,←sum_mul,←sum_mul,← Nat.cast_sum,← Nat.cast_sum] at up
  have eq₀ : ∑ i ∈ range S.steps, ((S.epochs i).count + (X.left i + X.right i)) =
      S.epochCount + Y.pivots := by rw [sum_add_distrib,X.split];rfl
  rw [eq₀] at up
  have ms : 0 ≤ S.mass := by
    unfold Cost.Scale.mass Epochs.mass
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have e₀ : ((S.epochCount+Y.pivots:ℕ):ℝ) ≤ workEvents S Y := by
    unfold workEvents;push_cast;linarith
  have e₁ : (X.flushes:ℝ) ≤ X.fullEvents := by
    apply Nat.cast_le.mpr;unfold Buffers.fullEvents;omega
  have hm : 0 ≤ multiplier η r n := by
    have := (chargedLanes_le r n).1
    unfold multiplier;positivity
  have hP := P.positive
  refine up.trans ((add_le_add
    (mul_le_mul_of_nonneg_right e₀ (by unfold workRate;positivity))
    (mul_le_mul_of_nonneg_right e₁ (by unfold fullRate;positivity))).trans ?_)
  unfold workRate fullRate ledger
  exact le_of_eq (by ring)

/-- The required local witnesses contain the two queues actually spent and
the cost of the forced pair of boundary flushes. Aggregation never resets
histories at a success internal to a Step. -/
def Issued (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (xs : List (Stage.Receipt c L R)) (cpu : ℕ) :=
  ∃ B T, ∃ k m : ℕ, Batch P σ τ B xs T k ∧ B.Empty ∧ (m:ℝ) ≤ P.double r n ∧ cpu = k+m

variable [DecidableEq E] [DecidableEq F] [DecidableEq L] [DecidableEq R] [Fintype E]
  {A Z : Stage c L R}

theorem whole (P : Engines e η g h) (X : Buffers S Y)
    (hn : r ≤ n) (wide : n ≤ N) (hη : 0 ≤ η)
    (u : Stage.Blocks A xs Z k)
    (size : S.steps = u.size)
    (left : X.left = u.flushLeft) (right : X.right = u.flushRight)
    (count : ∀ i, i < u.size → (S.epochs i).count = (u.epochs i).length)
    (cpu : ℕ → ℕ) (issues : ∀ i, i < u.size → Issued P σ τ (u.epochs i) (cpu i)) :
    ((∑ i ∈ range u.size,cpu i : ℕ):ℝ) ≤ P.mult*ledger X (multiplier η r n) := by
  have billed := budget P X hn wide hη
  rw [size] at billed
  rw [Nat.cast_sum]
  refine (sum_le_sum ?_).trans billed
  intro i hi
  have h := Finset.mem_range.mp hi
  obtain ⟨B,T,k,m,run,empty,endBill,eq⟩ := issues i h
  rw [eq,left,right,count i h]
  exact run.charge empty S.rankPos hn hη endBill

end
end WMI.PivotCache.Twin
