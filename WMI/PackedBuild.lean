import WMI.PackedMatrix
import WMI.PackedTensor
import Mathlib.Data.Fintype.EquivFin

/-!
# A compositional size-preserving compiler for packed arithmetic tapes

The space budget is a number of fresh wires. Every arithmetic gate gets
one such wire. Inputs and an explicit bank of one constant per field
element are read-only. Statements give existence of scalar traces with
correct wire lifetimes, not a RAM algorithm for constructing the traces.
-/

namespace WMI.Packed.Build
open WMI.Packed.Tape WMI.Packed.MatrixTape

variable {F I J K T : Type} [Semiring F] {m a b n : ℕ}

def Low (x : I → Fin m) (n : ℕ) : Prop := ∀ i, (x i).val < n

def Reads (s : Values F m) (x : I → Fin m) (u : I → F) : Prop :=
  ∀ i, s (x i) = some (u i)

def Holds (s t : Values F m) (n : ℕ) : Prop :=
  ∀ h : Fin m, h.val < n → t h = s h

omit [Semiring F] in
theorem Holds.reads {s t : Values F m} {x : I → Fin m} {u : I → F}
    (hf : Holds s t n) (hx : Low x n) (hu : Reads s x u) : Reads t x u :=
  fun i => (hf _ (hx i)).trans (hu i)

def exec (gs : List (Gate m)) (s : Values F m) := eval (· + ·) (· * ·) gs s

/-- The interface is extensional in input data, never in the generated tape:
the witnesses gs and y are chosen before any input scalars are quantified. -/
def Budget (f : (I → F) → J → F) (b : ℕ) : Prop :=
  ∀ ⦃m n : ℕ⦄ (d : F → Fin m) (x : I → Fin m), Low d n → Low x n → n+b ≤ m →
    ∃ (gs : List (Gate m)) (y : J → Fin m),
      gs.length ≤ b ∧ Low y (n+b) ∧
      ∀ (s : Values F m) (u : I → F), Reads s d id → Reads s x u →
        Holds s (exec gs s) n ∧ Reads (exec gs s) y (f u)

theorem Low.weaken {x : I → Fin m} (h : Low x n) (hn : n ≤ a) : Low x a :=
  fun i => (h i).trans_le hn

theorem Budget.weaken {f : (I → F) → J → F} (h : Budget f a) (hab : a ≤ b) :
    Budget f b := by
  intro m n d x hd hx space
  obtain ⟨gs,y,hg,hy,hv⟩ := h d x hd hx (by omega)
  exact ⟨gs,y,hg.trans hab, hy.weaken (by omega), hv⟩

theorem Budget.seq {f : (I → F) → J → F} {g : (J → F) → K → F}
    (hf : Budget f a) (hg : Budget g b) : Budget (fun u => g (f u)) (a+b) := by
  intro m n d x hd hx space
  obtain ⟨gs,y,hgs,hy,h₁⟩ := hf d x hd hx (by omega)
  obtain ⟨ht,z,hht,hz,h₂⟩ := hg d y (hd.weaken (by omega)) hy (by omega)
  refine ⟨gs ++ ht,z, by rw [List.length_append]; omega, hz.weaken (by omega), ?_⟩
  intro s u hs hu
  obtain ⟨hfs,hfy⟩ := h₁ s u hs hu
  obtain ⟨hft,hgz⟩ := h₂ _ (f u) (hfs.reads hd hs) hfy
  simp only [exec, eval, List.foldl_append]
  exact ⟨fun w hw => (hft w (by omega)).trans (hfs w hw), hgz⟩

theorem Budget.input {f : (I → F) → J → F} (hf : Budget f a) (g : I → K) :
    Budget (fun u => f (u ∘ g)) a := by
  intro m n d x hd hx space
  obtain ⟨gs,y,hgs,hy,hv⟩ := hf d (x ∘ g) hd (fun i => hx (g i)) space
  exact ⟨gs,y,hgs,hy,fun s u hs hu => hv s (u ∘ g) hs (fun i => hu (g i))⟩

theorem Budget.output {f : (I → F) → J → F} (hf : Budget f a) (g : K → J) :
    Budget (fun u => f u ∘ g) a := by
  intro m n d x hd hx space
  obtain ⟨gs,y,hgs,hy,hv⟩ := hf d x hd hx space
  refine ⟨gs,y ∘ g,hgs,fun i => hy (g i),?_⟩
  intro s u hs hu
  obtain ⟨h₁,h₂⟩ := hv s u hs hu
  exact ⟨h₁,fun i => h₂ (g i)⟩

theorem Budget.read (i : I) : Budget (fun u : I → F => fun _ : Unit => u i) 0 := by
  intro m n d x hd hx space
  exact ⟨[], fun _ => x i, le_rfl, fun _ => hx i, fun _ _ _ hu => ⟨fun _ _ => rfl, fun _ => hu i⟩⟩

theorem Budget.lit (z : F) : Budget (fun _ : I → F => fun _ : Unit => z) 0 := by
  intro m n d x hd hx space
  exact ⟨[], fun _ => d z, le_rfl, fun _ => hd z, fun _ _ hs _ => ⟨fun _ _ => rfl, fun _ => hs z⟩⟩

theorem Budget.bin {f g : (I → F) → Unit → F} (hf : Budget f a) (hg : Budget g b)
    (mul : Bool) :
    Budget (fun u (_ : Unit) => if mul then f u () * g u () else f u () + g u ()) (a+b+1) := by
  intro m n d x hd hx space
  obtain ⟨gs,y,hgs,hy,h₁⟩ := hf d x hd hx (by omega)
  obtain ⟨ht,z,hht,hz,h₂⟩ := hg (n := n+a) d x
    (hd.weaken (by omega)) (hx.weaken (by omega)) (by omega)
  let dst : Fin m := ⟨n+a+b, by omega⟩
  have ey : y () ≠ dst := by
    have hh := hy ()
    exact fun h => by rw [h] at hh; simp [dst] at hh
  have ez : z () ≠ dst := by
    have hh := hz ()
    exact fun h => by rw [h] at hh; simp [dst] at hh
  let q : Gate m := ⟨mul, y (), z (), dst, ey, ez⟩
  refine ⟨gs ++ ht ++ [q], fun _ : Unit => dst, by simp; omega,
    fun _ => by dsimp [dst]; omega, ?_⟩
  intro s u hs hu
  obtain ⟨h₃,h₄⟩ := h₁ s u hs hu
  obtain ⟨h₅,h₆⟩ := h₂ _ u (h₃.reads hd hs) (h₃.reads hx hu)
  have h₇ := h₅.reads hy h₄
  have hh : exec (gs ++ ht ++ [q]) s =
      q.step (· + ·) (· * ·) (exec ht (exec gs s)) := by
    simp [exec, eval]
  rw [hh]
  constructor
  · intro w hw
    have hw' : w ≠ dst := fun e => by rw [e] at hw; simp [dst] at hw; omega
    simp only [q, Gate.step, hw', ↓reduceIte]
    exact (h₅ w (by omega)).trans (h₃ w hw)
  · intro _
    cases hmul : mul <;> simp [q, hmul, Gate.step, Gate.op, h₇ (), h₆ ()]


private theorem batch (f : T → (I → F) → J → F) (hf : ∀ t, Budget (f t) a)
    (ts : List T) {m n : ℕ} (d : F → Fin m) (x : I → Fin m)
    (hd : Low d n) (hx : Low x n) (space : n+ts.length*a ≤ m) :
    ∃ (gs : List (Gate m)) (y : T × J → Fin m),
      gs.length ≤ ts.length*a ∧ Low y (n+ts.length*a) ∧
      ∀ (s : Values F m) (u : I → F), Reads s d id → Reads s x u →
        Holds s (exec gs s) n ∧
          ∀ t ∈ ts, ∀ j, exec gs s (y (t,j)) = some (f t u j) := by
  classical
  induction ts generalizing n with
  | nil => exact ⟨[],fun _ => d 0, by simp, fun _ => by simpa using hd 0,
      fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ h => False.elim (List.not_mem_nil h)⟩⟩
  | cons t ts ih =>
    rw [List.length_cons, Nat.succ_mul] at space ⊢
    obtain ⟨gs,y,hgs,hy,h₁⟩ := hf t d x hd hx (by omega)
    obtain ⟨ht,z,hht,hz,h₂⟩ :=
      ih (n := n+a) (hd.weaken (by omega)) (hx.weaken (by omega)) (by omega)
    refine ⟨gs ++ ht,fun i => if i.1 = t then y i.2 else z i,
      by rw [List.length_append]; omega, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact (hy.weaken (by omega)) _
      · exact (hz.weaken (by omega)) _
    · intro s u hs hu
      obtain ⟨h₃,h₄⟩ := h₁ s u hs hu
      obtain ⟨h₅,h₆⟩ := h₂ _ u (h₃.reads hd hs) (h₃.reads hx hu)
      have hh : exec (gs ++ ht) s = exec ht (exec gs s) := by simp [exec, eval]
      rw [hh]
      refine ⟨fun w hw => (h₅ w (by omega)).trans (h₃ w hw), ?_⟩
      intro z' h j
      dsimp only
      split
      · rename_i h'
        change z' = t at h'
        subst z'
        exact h₅.reads hy h₄ j
      · rename_i h'
        exact h₆ z' ((List.mem_cons.mp h).resolve_left h') j

theorem Budget.batch [Fintype T] (f : T → (I → F) → J → F) (hf : ∀ t, Budget (f t) a) :
    Budget (fun u (x : T × J) => f x.1 u x.2) (Fintype.card T*a) := by
  classical
  intro m n d x hd hx space
  let ts := (Finset.univ : Finset T).toList
  have hl : ts.length = Fintype.card T := by simp [ts]
  rw [← hl] at space ⊢
  obtain ⟨gs,y,hgs,hy,hv⟩ := Build.batch f hf ts d x hd hx space
  refine ⟨gs,y,hgs,hy,?_⟩
  intro s u hs hu
  obtain ⟨h₁,h₂⟩ := hv s u hs hu
  exact ⟨h₁,fun i => h₂ i.1 (by simp [ts]) i.2⟩

theorem Budget.tab [Fintype J] (f : (I → F) → J → F)
    (hf : ∀ j, Budget (fun u (_ : Unit) => f u j) a) :
    Budget f (Fintype.card J*a) :=
  (Budget.batch (fun j u (_ : Unit) => f u j) hf).output (fun j => (j, ()))

theorem Budget.form [Fintype T] (c : T → F) (idx : T → I) :
    Budget (fun u : I → F => fun _ : Unit => ∑ t, c t * u (idx t)) (Fintype.card T * 2) := by
  classical
  have h (ts : List T) :
      Budget (fun u : I → F => fun _ : Unit => (ts.map (fun t => c t * u (idx t))).sum)
        (ts.length * 2) := by
    induction ts with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul]; exact Budget.lit _
    | cons t ts ih =>
      have h₀ := (Budget.lit (I := I) (c t)).bin (Budget.read (idx t)) true
      have h₁ := h₀.bin ih false
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
      exact h₁.weaken (by omega)
  have hh := h (Finset.univ : Finset T).toList
  simpa [← List.sum_toFinset _ (Finset.nodup_toList _)] using hh

/-! ## Encoding and matrix input/output -/

abbrev Port (p k w : ℕ) := (Fin p × Fin k) ⊕ (Fin k × Fin w)
abbrev Cell (p w : ℕ) := Fin p × Fin w

variable {p k w : ℕ}

def feed (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F) : Port p k w → F
  | .inl (i,h) => A i h
  | .inr (h,j) => B h j

def write : F ⊕ Port p k w → Input F p k w
  | .inl x => .literal x
  | .inr (.inl (i,h)) => .left i h
  | .inr (.inr (h,j)) => .right h j

theorem Budget.circuit [Fintype F] {f : (Port p k w → F) → Cell p w → F}
    (h : Budget f b)
    (hfun : ∀ (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F)
      (i : Fin p) (j : Fin w), f (feed A B) (i,j) = (A * B) i j) :
    ∃ C : Circuit F p k w (Fintype.card (F ⊕ Port p k w) + b),
      C.Correct ∧ C.gates.length ≤ b := by
  let n := Fintype.card (F ⊕ Port p k w)
  let e : F ⊕ Port p k w ≃ Fin n := Fintype.equivFin _
  let d := fun z : F => Fin.castAdd b (e (.inl z))
  let x := fun j : Port p k w => Fin.castAdd b (e (.inr j))
  let init : Fin (n+b) → Input F p k w :=
    Fin.addCases (fun i => write (e.symm i)) (fun _ => .blank)
  have hd : Low d n := fun z => (e (.inl z)).isLt
  have hx : Low x n := fun j => (e (.inr j)).isLt
  obtain ⟨gs,y,hg,_,hv⟩ := h d x hd hx le_rfl
  let C : Circuit F p k w (n+b) := ⟨init,gs,fun i j => y (i,j)⟩
  refine ⟨C,?_,hg⟩
  intro A B i j
  have hl : Reads (C.init A B) d id := by
    intro z
    simp [Circuit.init, C, d, init, write, Input.read]
  have hr : Reads (C.init A B) x (feed A B) := by
    rintro (⟨i,h⟩|⟨h,j⟩) <;> simp [Circuit.init, C, x, init, write, Input.read, feed]
  rw [← hfun]
  exact (hv _ _ hl hr).2 (i,j)

theorem Budget.join {f : (I → F) → J → F} {g : (I → F) → K → F}
    (hf : Budget f a) (hg : Budget g b) :
    Budget (fun u => Sum.elim (f u) (g u)) (a+b) := by
  intro m n d x hd hx space
  obtain ⟨gs,y,hgs,hy,h₁⟩ := hf d x hd hx (by omega)
  obtain ⟨ht,z,hht,hz,h₂⟩ := hg (n := n+a) d x
    (hd.weaken (by omega)) (hx.weaken (by omega)) (by omega)
  refine ⟨gs ++ ht, Sum.elim y z, by rw [List.length_append]; omega, ?_, ?_⟩
  · rintro (i|i)
    · exact (hy.weaken (by omega)) i
    · exact (hz.weaken (by omega)) i
  · intro s u hs hu
    obtain ⟨h₃,h₄⟩ := h₁ s u hs hu
    obtain ⟨h₅,h₆⟩ := h₂ _ u (h₃.reads hd hs) (h₃.reads hx hu)
    have hh : exec (gs ++ ht) s = exec ht (exec gs s) := by simp [exec, eval]
    rw [hh]
    refine ⟨fun w hw => (h₅ w (by omega)).trans (h₃ w hw), ?_⟩
    rintro (i|i)
    · exact h₅.reads hy h₄ i
    · exact h₆ i

end WMI.Packed.Build
