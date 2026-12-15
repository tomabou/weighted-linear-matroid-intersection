import WMI.CostProfileBoot

/-! Physical packed matrices and the protected source/tape cells used
across an ordered tensor DFS. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
open WMI.Cost.Merge (OrderedTape)
variable {F : Type} [Field F] {b q h m p i : ℕ} {s t : State b} {g : Layout}
variable {W W' : Word b → Prop}

def rowWords (g : Layout) (q : ℕ) := g.packets*q

def matrixBand (g : Layout) (q src rows : ℕ) (a : Word b) :=
  src≤a.val ∧ a.val < src+rows*rowWords g q

def tapeBand (g : Layout) (i rows : ℕ) (a : Word b) :=
  g.out i ≤ a.val ∧ a.val < g.out i+rows+1

def keepParent (g : Layout) (q i src rows : ℕ) (W : Word b → Prop) (a : Word b) :=
  W a ∨ a = word b (g.ptr i) ∨ matrixBand g q src rows a

def keepLeft (g : Layout) (i rows : ℕ) (W : Word b → Prop) (a : Word b) :=
  W a ∨ tapeBand g (2*i) rows a

def PackedMat (e : F ≃ Fin q) (s : State b) (g : Layout) (src : ℕ) (M : Matrix (Fin m) (Fin g.columns) F) :=
  ∀ row : Fin m, ∀ j < g.packets, ∀ lane : Fin b, lane.val<g.lanes →
    ∀ H : j*g.lanes+lane.val<g.columns,
      Enc (Image.codec e) s (word b (src+row.val*rowWords g q+j*q)) lane
        (M row ⟨j*g.lanes+lane.val,H⟩)

structure Resident (e : F ≃ Fin q) (s : State b) (g : Layout) (i src : ℕ)
    (M : Matrix (Fin m) (Fin g.columns) F) : Prop where
  pointer : s.mem (word b (g.ptr i)) = word b src
  matrix : PackedMat e s g src M

omit [Field F] in
theorem PackedMat.top {z src : ℕ} {e : F ≃ Fin q}
    {M : Matrix (Fin (m+z)) (Fin g.columns) F} (A : PackedMat e s g src M) :
    PackedMat e s g src (top M) :=
  fun row j hj lane hl H => A (Fin.castAdd z row) j hj lane hl H

omit [Field F] in
theorem PackedMat.one {src : ℕ} {e : F ≃ Fin q}
    {M : Matrix (Fin 1) (Fin g.columns) F} (A : PackedMat e s g src M) :
    WMI.Cost.Leaf.PackedRow e s src g.packets g.lanes M := by
  intro j hj lane hl hp
  simpa using A 0 j hj lane hl hp

omit [Field F] in
theorem PackedMat.frame {src : ℕ} {e : F ≃ Fin q}
    {M : Matrix (Fin m) (Fin g.columns) F} (A : PackedMat e s g src M)
    (R : src+m*rowWords g q≤2^b)
    (H : ∀ a : Word b, matrixBand g q src m a → t.mem a=s.mem a) :
    PackedMat e t g src M := by
  intro row j hj lane hl hp sym
  have hs : slot (Image.codec e) (word b (src+row.val*rowWords g q+j*q)) sym =
    word b (src+row.val*rowWords g q+j*q+(e sym).val) := wAdd _ _
  have hsmall : j*q+(e sym).val < rowWords g q := by
    have hle := Nat.mul_le_mul_right q (show j+1≤g.packets by omega)
    have hv := (e sym).isLt
    rw [Nat.succ_mul] at hle
    unfold rowWords
    omega
  have haddr : row.val*rowWords g q+j*q+(e sym).val < m*rowWords g q := by
    have hle := Nat.mul_le_mul_right (rowWords g q) (show row.val+1≤m from row.isLt)
    rw [Nat.succ_mul] at hle
    omega
  unfold hit
  rw [H _ (by rw [hs];unfold matrixBand;rw [word_exact (by omega)];omega)]
  exact A row j hj lane hl hp sym

omit [Field F] in
theorem Resident.frame {src : ℕ} {e : F ≃ Fin q}
    {M : Matrix (Fin m) (Fin g.columns) F} (A : Resident e s g i src M)
    (R : src+m*rowWords g q≤2^b)
    (H : ∀ a : Word b, a = word b (g.ptr i) ∨ matrixBand g q src m a → t.mem a=s.mem a) :
    Resident e t g i src M :=
  ⟨(H _ (.inl rfl)).trans A.pointer,A.matrix.frame R (fun a ha => H a (.inr ha))⟩

def OrderedTape.frameBand {rows : ℕ} {Y : Finset (Fin g.columns)}
    (A : OrderedTape s (g.out i) Y) (hl : Y.card≤rows) (R : g.out i+rows+1<2^b)
    (H : ∀ a : Word b, tapeBand g i rows a → t.mem a=s.mem a) :
    OrderedTape t (g.out i) Y := by
  refine ⟨A.indices,⟨?_,?_⟩,A.ordered,A.represents⟩
  · have hx := H (word b (g.out i)) (by unfold tapeBand;rw [word_exact (by omega)];omega)
    rw [hx]
    exact A.counted.1
  · have helper {xs : List ℕ} {w : ℕ} (T : WMI.Cost.Merge.Tape s w xs)
        (lo : g.out i≤w) (hi : w+xs.length≤g.out i+rows+1) :
        WMI.Cost.Merge.Tape t w xs := by
      induction xs generalizing w with
      | nil => trivial
      | cons a as ih =>
        refine ⟨?_,ih T.2 (by omega) (by simpa [Nat.add_assoc,Nat.add_comm 1] using hi)⟩
        have hw : w < 2^b := by simp only [List.length_cons] at hi;omega
        rw [H _ (by unfold tapeBand;rw [word_exact hw];simp only [List.length_cons] at hi;omega)]
        exact T.1
    exact helper A.counted.2 (by omega) (by rw [A.length_eq];omega)

theorem Keep.mono (H : Keep W p s t) (h : ∀ a, W' a → W a) : Keep W' p s t :=
  ⟨H.regs,H.lower,fun a ha => H.watch a (h a ha)⟩

theorem Job.mono {C : Calls} {d k : ℕ} (J : Job C W i h p d s k t) (hw : ∀ a, W' a → W a) :
    Job C W' i h p d s k t := by
  induction J with
  | leaf e keep => exact .leaf e (keep.mono hw)
  | node lv lk lj r rk rj z zk ihL ihR => exact .node lv (lk.mono hw) ihL r (rk.mono hw) ihR z (zk.mono hw)

theorem Plan.size_le {M : Matrix (Fin (height h)) (Fin g.columns) F} {Y : Finset (Fin g.columns)}
    (J : Plan h M Y) : Y.card≤height h := by
  have hi := LinearIndependent.fintype_card_le_finrank J.correct.indep
  simpa [Module.finrank_fintype_fun_eq_card] using hi

end WMI.Cost.ProfileDriver

