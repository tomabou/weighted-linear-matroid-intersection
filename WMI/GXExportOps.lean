import WMI.GXExportPorts

/-! # Register preservation across the three numerical loops -/
namespace WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

def load (side : Bool) := Cmd.seq (block (pick side)) Select.grid
def flip (q : ℕ) := Cmd.seq (block swap) (Planes.code q)
def put (side : Bool) := Cmd.seq (block (dense side)) Compact.grid
def left (q : ℕ) := Cmd.seq (load false) (.seq (flip q) (put false))
def right := Cmd.seq (load true) (put true)
def main (q : ℕ) := Cmd.seq (left q) right

def scratch (j : Reg) := decide (j.val<70 ∨ 180≤j.val ∧ j.val≤199)

theorem transpose_ok (q : ℕ) : Rank.check scratch (flip q)=true := by
  have pass : Rank.check scratch Rect.cold = true := by decide
  have cover (xs : List (Fin q)) : Rank.check scratch (Planes.each xs)=true := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      have ok : Rank.check scratch (block (Planes.before j.val))=true := rfl
      rw [Planes.each,Rank.check,Planes.plane,Rank.check,ok,pass,ih]
      rfl
  have good : Rank.check scratch (block swap)=true := rfl
  rw [flip,Rank.check,good,Planes.code,cover]
  rfl

theorem main_ok (q : ℕ) : Rank.check scratch (main q)=true := by
  have left_load : Rank.check scratch (load false)=true := by decide
  have left_put : Rank.check scratch (put false)=true := by decide
  have right_ok : Rank.check scratch right=true := by decide
  rw [main,Rank.check,right_ok,left,Rank.check,left_load,Rank.check,transpose_ok,left_put]
  rfl

variable {c : Cmd}

theorem Pins.keep (C : Pins P r n H s) (run : Exec c s k t) (ok : Rank.check scratch c=true) :
    Pins P r n H t := by
  have save := Rank.frame run ok
  cases C
  constructor
  all_goals first | (rw [save _ (by decide)];assumption) |
    (intro side;rw [save _ (by cases side <;> decide)];apply_assumption)

def Preserve (s t : State b) := ∀ j : Reg, Bank.Control j ∨ j.val=140 ∨
    (226≤j.val ∧ j.val≤234) → t.reg j=s.reg j

theorem protect (run : Exec c s k t) (ok : Rank.check scratch c=true) :
    Preserve s t := by
  intro j alt
  apply Rank.frame run ok
  rcases alt with hj|hj|hj
  · simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold scratch;rw [hj];decide
  · simp only [scratch,decide_eq_false_iff_not];omega

end WMI.PivotCache.Rebase.Register.Export
