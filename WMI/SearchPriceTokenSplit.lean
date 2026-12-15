import WMI.SearchPriceTokens
import WMI.SearchTreePanels

/-! At a split, inherited active records belong to a unique child.
Only a real delayed mate or a newly introduced crossing can be added. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Recursive WMI.Search.RouteRAM
variable {V : Seen} {f g : Frozen} {xs : List Token} {top U t : ℕ}

theorem own_pull (f : Frozen) (xs : List Token) (j : ℕ) :
    (pull (active f.rank f.cut) j xs).countP own = xs.countP (active f.rank f.cut) := by
  induction xs generalizing j with
  | nil => simp [pull,own]
  | cons x xs ih =>
    cases x with
    | keep e => simp [pull,active,ih]
    | plain v | cross v =>
      by_cases H : f.cut ≤ f.rank v
      · simp [pull,own,active,ih,List.countP_cons,H]
      · simp [pull,active,ih,H]

theorem own_partition (f : Frozen) (xs : List Token) :
    xs.countP (deferred f)+xs.countP (active f.rank f.cut)=xs.countP own := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | keep e => simpa [deferred,own,active] using ih
    | plain v | cross v =>
      by_cases H : f.cut ≤ f.rank v
      · simp [deferred,own,active,List.countP_cons,H];omega
      · simp [deferred,own,active,List.countP_cons,H,Nat.add_comm];omega

theorem firstRows_own (cols : Seen) (support : Support) (prior : Seen) (ys : List Packet) :
    (firstRows cols support prior ys).countP own ≤ ys.countP seedPacket+remaining cols support prior := by
  induction ys generalizing prior with
  | nil => simp [firstRows]
  | cons a ys ih =>
    cases a with
    | frame e => simpa [firstRows,own,seedPacket] using ih prior
    | seed v =>
      have H := ih prior
      simp only [firstRows,List.countP_cons,own,seedPacket,ite_true]
      omega
    | row v =>
      rw [firstRows,List.countP_append]
      simp only [List.countP_cons,seedPacket,ite_false,Nat.add_zero,Bool.false_eq_true]
      have A := (ih (v::prior))
      have B := List.countP_le_length (p:=own)
        (l:=((table cols support v).filter (fun x => !(prior.any (fun j => support j x)))).map Token.cross)
      rw [List.length_map] at B
      have C := removes cols support prior v
      omega

theorem own_split (pass : Track g f V top (t+1) U xs) (closed : Closed g V)
    (k : ℕ) (caps : Budget) :
    (Nested.calls (Nested.high f k) xs).countP own +
        (Nested.calls f (insertions f k xs caps)).countP own ≤
      xs.countP own + 4*(window V (Nested.high f k) top).length+
        (Nested.high f k).dag.columns.length := by
  have D := seeds_ticks (f:=Nested.high f k) (top:=top) (pass.base.closed closed) xs pass.nodes
    (fun x hx => by have H := pass.limit x hx;cases x <;> exact H) caps
  have M := firstRows_own (Nested.high f k).dag.columns (Nested.high f k).dag.support []
    (outHigh f k xs caps)
  have R : remaining (Nested.high f k).dag.columns (Nested.high f k).dag.support [] ≤
      (Nested.high f k).dag.columns.length := List.length_filter_le _ _
  have P := own_partition (Nested.high f k) xs
  unfold insertions Nested.calls
  rw [own_pull,own_pull]
  have collect : (Nested.crossings f k (outHigh f k xs caps)).countP (active f.rank f.cut) ≤
      (Nested.crossings f k (outHigh f k xs caps)).countP own := by
    generalize Nested.crossings f k (outHigh f k xs caps) = ls
    induction ls with
    | nil => simp
    | cons x xs ih =>
      cases x with
      | keep e => simpa [own,active] using ih
      | plain v | cross v =>
        by_cases H : f.cut ≤ f.rank v <;> simp [own,active,List.countP_cons,H] <;> omega
  change (Nested.crossings f k (outHigh f k xs caps)).countP own ≤ _ at M
  unfold outHigh at M collect ⊢
  omega

end WMI.Search.Build
