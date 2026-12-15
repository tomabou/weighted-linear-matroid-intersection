import WMI.GXForm

/-! # Concatenating arithmetic macro assignments without aliases -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM
open WMI.PivotCache.Bank (Controls Control)

abbrev Script := List (Reg × Expr)

def dst (j : Reg) := decide (j.val=10 ∨ j.val=13 ∨ 30≤j.val ∧ j.val≤87 ∨
  125≤j.val ∧ j.val≤132 ∨ j.val=137 ∨ j.val=231 ∨ j.val=242)

def code : Script → List Op
  | [] => []
  | (d,x)::xs => x.emit 0 ++ (.mov d (temp 0))::code xs

def valid : Script → Bool
  | [] => true
  | (d,x)::xs => dst d && decide (x.depth ≤ 26) && decide (d ∉ xs.map Prod.fst) && valid xs

def Stable {b : ℕ} (s t : State b) :=
  ∀ j, Safe 0 j → dst j = false → t.reg j = s.reg j

structure Written {b : ℕ} (s t : State b) (xs : Script) (ρ : Param → ℕ) : Prop where
  get : ∀ (i : ℕ) (j : Reg) (x : Expr), xs[i]? = some (j,x) → t.reg j = word b (x.eval ρ)
  keep : ∀ j, Safe 0 j → j ∉ xs.map Prod.fst → t.reg j = s.reg j
  stable : Stable s t
  mem : t.mem = s.mem

variable {b : ℕ} {s t : State b} {xs : Script} {ρ : Param → ℕ}

theorem Stable.given (h : Stable s t) (H : Given s ρ) : Given t ρ := by
  intro p
  rw [h _ (pin_safe _ _) (by cases p <;> decide),H]

theorem Stable.controls (h : Stable s t) : Controls s t := by
  intro j hj
  apply h
  all_goals
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | (unfold Safe;decide)

theorem assign (H : Given s ρ) (ok : valid xs = true) :
    Written s (execute (code xs) s) xs ρ := by
  induction xs generalizing s with
  | nil => exact ⟨by simp,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩
  | cons dx xs ih =>
    obtain ⟨d,x⟩ := dx
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨target,depth⟩,fresh⟩,good⟩ := ok
    have ds : Safe 0 d := by simp only [dst,decide_eq_true_eq] at target;unfold Safe;omega
    let u := execute (x.emit 0) s
    let v := u.put d (u.reg (temp 0))
    have e : Result s u 0 (x.eval ρ) := x.correct H (by omega)
    have unchanged (j : Reg) (safe : Safe 0 j) (ne : j ≠ d) : v.reg j = s.reg j :=
      (State.put_ne _ _ ne).trans (e.reg _ safe)
    have kept : Stable s v := by
      intro j safe notTarget
      apply unchanged j safe
      rintro rfl;rw [notTarget] at target;contradiction
    have tail := ih (kept.given H) good
    rw [code,execute_append,execute_cons]
    change Written s (execute (code xs) v) ((d,x)::xs) ρ
    refine ⟨?_,?_,fun j hj h => (tail.stable _ hj h).trans (kept _ hj h),tail.mem.trans e.mem⟩
    · intro i j y hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at hi
        obtain ⟨rfl,rfl⟩ := hi
        rw [tail.keep _ ds fresh,show v.reg d = u.reg (temp 0) from State.put_eq _ _ _,e.value]
      | succ i => exact tail.get i j y hi
    · intro j hj hv
      simp only [List.map_cons,List.mem_cons,not_or] at hv
      rw [tail.keep _ hj hv.2, unchanged _ hj hv.1]

end WMI.GX.Net.Physical.Book.Link.Build.Form
