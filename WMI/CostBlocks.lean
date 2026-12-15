import WMI.GXContinue
import WMI.SearchCostBridge

/-!
# Group a real GX journey into maximal same-price steps

No auxiliary search, rebasing, or reorder is used here. Successes are
grouped until the first actual miss; the miss is the last epoch of the
old step. The next step begins *after* the strict price increase. The
first burst can be empty; every subsequent burst starts with the
success guaranteed by Journey.adjust. Charged first-entry inventory
is delegated to a separate refinement.
-/

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Cost
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E]

abbrev Receipt (c : Scale D₀ D₁) (F₀ F₁ : Type) := Stage c F₀ F₁ × ℕ × List Event

variable {a b out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {cap : ℕ} {es : List Event}

/-- A chronological sequence of consecutive committed epochs. -/
inductive Burst : Stage c F₀ F₁ → List (Receipt c F₀ F₁) → Stage c F₀ F₁ → Prop where
  | nil (a : Stage c F₀ F₁) : Burst a [] a
  | cons {a b u : Stage c F₀ F₁} {cap es tail}
      (win : a.Commit b cap es) (rest : Burst b tail u) : Burst a ((a,cap,es)::tail) u

omit [Fintype E] in
theorem Commit.same_delta (h : a.Commit b cap es) :
    b.state.deficit+1 = a.state.deficit ∧ b.delta = a.delta := by
  obtain ⟨_,_,ps,_,m,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hd,hs,_⟩ := h
  exact ⟨hs,hd⟩

omit [Fintype E] in
theorem Burst.effect (h : Burst a tape b) :
    tape.length + b.state.deficit = a.state.deficit ∧ b.delta = a.delta := by
  induction h with
  | nil => simp
  | cons win _ ih =>
    have hx := win.same_delta
    exact ⟨by simp only [List.length_cons];omega,ih.2.trans hx.2⟩

/-- Each node stores the actual suffix of receipts inhabiting that
step. The index counts successes of the head step. -/
inductive Blocks : Stage c F₀ F₁ → List (Receipt c F₀ F₁) → Stage c F₀ F₁ → ℕ → Type where
  | last {a b : Stage c F₀ F₁} {wins} (run : Burst a wins b) (done : b.state.deficit = 0) :
      Blocks a wins b wins.length
  | more {a b next out : Stage c F₀ F₁} {wins tail cap es k}
      (run : Burst a wins b) (miss : b.Restart next cap es)
      (rest : Blocks next tail out k) (progress : 0 < k) :
      Blocks a (wins ++ (b,cap,es)::tail) out wins.length

variable {k : ℕ}

/-- Insert a true success at the front of the existing block, not an
extra Augment Step. Thus the decomposition has no spurious phase changes. -/
def Blocks.prepend (win : a.Commit b cap es) (u : Blocks b tape out k) :
    Blocks a ((a,cap,es)::tape) out (k+1) := by
  cases u with
  | last streak done => exact .last (.cons win streak) done
  | more streak miss rest progress => exact .more (.cons win streak) miss rest progress

theorem Journey.split (h : a.Journey tape out) : ∃ k, Nonempty (Blocks a tape out k) := by
  induction h with
  | finish a done => exact ⟨0,⟨.last (.nil _) done⟩⟩
  | direct win _ ih =>
    obtain ⟨k,⟨u⟩⟩ := ih
    exact ⟨_,⟨u.prepend win⟩⟩
  | adjust miss win _ ih =>
    obtain ⟨k,⟨u⟩⟩ := ih
    exact ⟨0,⟨.more (.nil _) miss (u.prepend win) (Nat.succ_pos _)⟩⟩

namespace Blocks
variable (u : Blocks a tape out k)

def size : {a out : Stage c F₀ F₁} → {tape : List (Receipt c F₀ F₁)} → {k : ℕ} →
    Blocks a tape out k → ℕ
  | _,_,_,_,.last _ _ => 1
  | _,_,_,_,.more _ _ t _ => t.size+1

def stateAt : {a out : Stage c F₀ F₁} → {tape : List (Receipt c F₀ F₁)} → {k : ℕ} →
    Blocks a tape out k → ℕ → Stage c F₀ F₁
  | a,_,_,_,_,0 => a
  | _,out,_,_,.last _ _,_+1 => out
  | _,_,_,_,.more _ _ t _,i+1 => t.stateAt i

def successes : {a out : Stage c F₀ F₁} → {tape : List (Receipt c F₀ F₁)} → {k : ℕ} →
    Blocks a tape out k → ℕ → ℕ
  | _,_,_,k,_,0 => k
  | _,_,_,_,.last _ _,_+1 => 0
  | _,_,_,_,.more _ _ t _,i+1 => t.successes i

def epochs : {a out : Stage c F₀ F₁} → {tape : List (Receipt c F₀ F₁)} → {k : ℕ} →
    Blocks a tape out k → ℕ → List (Receipt c F₀ F₁)
  | _,_,wins,_,.last _ _,0 => wins
  | _,_,_,_,.last _ _,_+1 => []
  | _,_,_,_,.more (b:=b) (wins:=wins) (cap:=cap) (es:=es) _ _ _ _,0 => wins ++ [(b,cap,es)]
  | _,_,_,_,.more _ _ t _,i+1 => t.epochs i

theorem size_pos : 0 < u.size := by cases u <;> simp [size]
theorem zero_eq : u.stateAt 0 = a := by cases u <;> rfl
theorem success_zero : u.successes 0 = k := by cases u <;> rfl

theorem end_eq : u.stateAt u.size = out := by
  induction u with
  | last => rfl
  | more _ _ _ _ ih => exact ih

include u in
theorem finish : out.state.deficit = 0 := by
  induction u with
  | last _ h => exact h
  | more _ _ _ _ ih => exact ih

theorem decrease (i : ℕ) (hi : i < u.size) :
    (u.stateAt i).state.deficit = u.successes i + (u.stateAt (i+1)).state.deficit := by
  induction u generalizing i with
  | last w _ =>
    have he : i=0 := by simpa [size] using hi
    subst i
    exact w.effect.1.symm
  | more w miss rest _ ih =>
    cases i with
    | zero =>
      simp only [stateAt,zero_eq,successes]
      rw [miss.effects.1]
      exact w.effect.1.symm
    | succ i =>
      exact ih i (by simp only [size] at hi;omega)

theorem progress (i : ℕ) (hi : i < u.size) (hp : 0 < i) : 0 < u.successes i := by
  induction u generalizing i with
  | last => simp only [size] at hi;omega
  | more _ _ rest hr ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => exact (rest.success_zero.symm ▸ hr)
      | succ i => exact ih _ (by simp only [size] at hi;omega) (Nat.succ_pos _)

theorem advance (i : ℕ) (hi : i+1<u.size) :
    (u.stateAt i).delta < (u.stateAt (i+1)).delta := by
  induction u generalizing i with
  | last => simp only [size] at hi;omega
  | more w miss rest _ ih =>
    cases i with
    | zero =>
      simp only [stateAt,zero_eq]
      rw [←w.effect.2]
      exact miss.effects.2.1
    | succ i => exact ih _ (by simp only [size] at hi;omega)

theorem count (i : ℕ) : (u.epochs i).length ≤ u.successes i+1 := by
  induction u generalizing i with
  | last =>
    cases i <;> simp [epochs,successes]
  | more _ _ _ _ ih =>
    cases i with
    | zero => simp [epochs,successes]
    | succ i => exact ih i

theorem flatten :
    ((List.range u.size).flatMap u.epochs) = tape := by
  induction u with
  | last => simp [size,epochs]
  | more _ _ tail _ ih =>
    rw [size,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    change _ ++ (List.range tail.size).flatMap tail.epochs = _
    rw [ih,epochs,List.append_assoc]
    rfl

end Blocks
end
end WMI.GX.Net.Priority.Stage

