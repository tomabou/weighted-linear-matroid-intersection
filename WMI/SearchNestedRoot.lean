import WMI.SearchNestedStep

/-! # Zero cut at the outermost call and the actual input markers -/
namespace WMI.Search.Nested
open Cut Recursive RouteRAM
variable {f : Frozen} {k top : ℕ} {g : DAG} {x : Token} {v : Node} {m : Seen}
variable {p q : Skeleton} {xs : List Token} {ys : List Packet} {caps : Budget}

variable {i : Bool} {a : ℕ} {w : Node}
open Atom

variable {ss : List Seed}

/-- At the root every source is active. The stored high/low bit
only matters when relating this view back to the original epoch. -/
def roots (ss : List Seed) := ss.flatMap fun a =>
  [Token.keep (.marker a.1),.plain (Stack.forget a.2)]

def full (f : Frozen) := { f with cut := 0 }

theorem full_high (f : Frozen) : high (full f) f.cut = f := by
  have id : f.cols.filter (fun v => decide (0 ≤ f.rank v)) = f.cols := by simp
  unfold high full
  simp only [id]

theorem root_fresh (ss : List Seed) : ∀ x ∈ roots ss, Fresh x := by
  intro x hx
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> trivial

def Correct (f : Frozen) (ss : List Seed) :=
  ∀ x ∈ ss, x.2 = f.part (Stack.forget x.2)

theorem seeds (ok : Correct f ss) :
    EquivTree (forest (forestHigh f) (roots ss)) (forest (seedPlan f.dag) ss) := by
  intro s
  induction ss generalizing s with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨own,tail⟩ := List.forall_mem_cons.mp ok
    have single : forestHigh f (.plain (Stack.forget a.2)) =
        (match a.2 with
         | .inl n => highTree f.dag n
         | .inr n => .emit (.seed n)) := by
      rcases a with ⟨i,v|v⟩ <;>
        by_cases upper : f.cut ≤ f.rank v <;>
        simp [Stack.forget,Frozen.part,Sum.elim,upper,forestHigh,highCall] at own ⊢
    rw [show roots (a::as) =
      .keep (.marker a.1) :: .plain (Stack.forget a.2) :: roots as from rfl,
      forest,forest,forest,seedPlan,single]
    simp only [forestHigh,scan,ih tail,List.append_assoc]
    rfl

theorem root_cut (h : Ordered f) (ok : Correct f ss) (caps : Budget) :
    let highTape := walk id Packet.cost (forest (seedPlan f.dag) ss) [] caps (fun _ _ => [])
    let lower := firstRows f.dag.columns f.dag.support [] highTape
    result (full f) (roots ss) caps =
      clip Packet.cost caps (scan (forest (expand (full f)) lower) []).1 := by
  have ord : Ordered (full f) := h
  have e := step ord (show (full f).cut ≤ f.cut from Nat.zero_le _) (root_fresh ss) caps
  rw [crossings,full_high,result,seeds ok _] at e
  rw [walk_eq,List.map_id]
  exact e.symm

def erase : List Packet → List Packet
 | [] => []
 | .row _::ys => erase ys
 | .seed v::ys => .seed v::erase ys
 | .frame e::ys => .frame e::erase ys

theorem erase_append (as bs : List Packet) : erase (as++bs) = erase as ++ erase bs := by
  induction as with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.cons_append,erase,ih]

theorem erase_clip (caps : Budget) (ys : List Packet) :
    erase (clip Packet.cost caps ys) = clip Packet.cost caps (erase ys) := by
  induction ys generalizing caps with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | row | seed => simp [erase,clip_cons,Packet.cost,debit,stop,ih]
    | frame e =>
      rw [clip_cons,erase,erase,clip_cons]
      split
      · rfl
      · rw [ih]

theorem erase_accept (caps : Budget) (ys : List Packet) :
    Trim.accepted caps (erase ys) = Trim.accepted caps ys := by
  induction ys generalizing caps with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | row => exact ih _
    | frame | seed => rw [erase,Trim.accepted,Trim.accepted,ih]

end WMI.Search.Nested
