import WMI.GXRankScan

/-!
# Fixed normalized ranking program

The 8-pass stable radix and fused tie scan share one scratch interval.
Registers 139 through 219 may be live across the call: all such
registers used here (including the seed cursor and bit counters) are
explicitly saved and restored. Registers 240,241,242 pass the original
key address, endpoint count, and scratch base.
-/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix

variable {b p a n k : ℕ} {s t : State b} {es : List Adjust.Entry}

def allowed (f : Reg → Bool) : Op → Bool
  | .lit d _ | .mov d _ | .alu _ d _ _ | .load d _ => f d
  | .store .. => true

def check (f : Reg → Bool) : Cmd → Bool
  | .skip => true
  | .op op => allowed f op
  | .seq g h | .branch _ g h => check f g && check f h
  | .loop _ g => check f g

theorem frame {f : Reg → Bool} {c : Cmd} (e : Exec c s k t)
    (writes : check f c = true) (j : Reg) (hj : f j = false) : t.reg j = s.reg j := by
  apply preserved e
  clear e
  induction c with
  | skip => rfl
  | op op =>
    have ne (d : Reg) (hd : f d = true) : d ≠ j := by rintro rfl;rw [hd] at hj;contradiction
    cases op <;> simp only [check,allowed] at writes <;> simp only [stable,avoid,bne_iff_ne]
    all_goals first | rfl | exact ne _ writes
  | seq g h ih ik | branch _ g h ih ik =>
    simp only [check,Bool.and_eq_true] at writes
    simp only [stable,ih writes.1,ik writes.2,Bool.and_true]
  | loop _ g ih => exact ih writes

def save : List Op := [.mov 0 139,.mov 1 140,.mov 2 141,.mov 3 142,.mov 4 143,
  .mov 5 144,.mov 6 145,.mov 7 146,.mov 8 147,.mov 9 152,.mov 10 188,.mov 11 190,.mov 12 201]
def restore : List Op := [.mov 139 0,.mov 140 1,.mov 141 2,.mov 142 3,.mov 143 4,
  .mov 144 5,.mov 145 6,.mov 146 7,.mov 147 8,.mov 152 9,.mov 188 10,.mov 190 11,.mov 201 12]
def main := Cmd.seq sortCode scanCode
def program := Cmd.seq (block save) (.seq main (block restore))
def clocksUsed (n : ℕ) := 13+((sortTicks n+(7+(16*n+1)))+13)

def clobber (j : Reg) :=
  decide (63 ≤ j.val ∧ j.val ≤ 72 ∨ 130 ≤ j.val ∧ j.val ≤ 147 ∨ j.val = 152 ∨
    j.val = 188 ∨ j.val = 190 ∨ j.val = 201)

theorem sort_ok : check clobber sortCode = true := by
  have sched (m : ℕ) : check clobber (schedule m) = true := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [schedule,check,ih,Bool.and_true]
      decide
  rw [sortCode,check,sched,Bool.and_true]
  decide

theorem main_ok : check clobber main = true := by
  rw [main,check,sort_ok,Bool.true_and]
  decide

def Active (j : Reg) := 12 < j.val ∧ (j.val < 63 ∨ 72 < j.val ∧ j.val < 130 ∨ 138 < j.val)

theorem saved (e : Exec main (execute save s) k t) (j : Reg) (hj : Active j) :
    (execute restore t).reg j = s.reg j := by
  have backup (u : Reg) (hu : u.val ≤ 12) : t.reg u = (execute save s).reg u :=
    frame e main_ok _ (by simp only [clobber,decide_eq_false_iff_not];omega)
  by_cases ht : j=139 ∨ j=140 ∨ j=141 ∨ j=142 ∨ j=143 ∨ j=144 ∨ j=145 ∨ j=146 ∨ j=147 ∨
      j=152 ∨ j=188 ∨ j=190 ∨ j=201
  · rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact backup 0 (by decide)
    · exact backup 1 (by decide)
    · exact backup 2 (by decide)
    · exact backup 3 (by decide)
    · exact backup 4 (by decide)
    · exact backup 5 (by decide)
    · exact backup 6 (by decide)
    · exact backup 7 (by decide)
    · exact backup 8 (by decide)
    · exact backup 9 (by decide)
    · exact backup 10 (by decide)
    · exact backup 11 (by decide)
    · exact backup 12 (by decide)
  unfold Active at hj
  simp only [Fin.ext_iff] at ht
  have clear : clobber j = false := by
    simp only [clobber,decide_eq_false_iff_not]
    omega
  have pre : (execute save s).reg j = s.reg j :=
    frame (block_exec _ _) (f:=fun d => decide (d.val ≤ 12)) (by decide) j
      (by simp only [decide_eq_false_iff_not];omega)
  have post : (execute restore t).reg j = t.reg j :=
    frame (block_exec _ _) (f:=clobber) (by decide) j clear
  exact post.trans ((frame e main_ok j clear).trans pre)

theorem run (room : Bounds b a p es.length) (small : Small es) (tape : Adjust.Tape s a es)
    (keys : s.reg 240 = word b a) (count : s.reg 241 = word b es.length)
    (loc : s.reg 242 = word b p) :
    ∃ t, Exec program s (clocksUsed es.length) t ∧
      Adjust.Tape t a (es.map (normalize (levels es))) ∧
      (∀ j, Active j → t.reg j = s.reg j) ∧
      ∀ x : Word b, (x.val < a ∨ a+4*es.length ≤ x.val) →
        (x.val < p ∨ last p es.length ≤ x.val) → t.mem x = s.mem x := by
  have tp := tape_below (t:=execute save s) tape
    (room.above.trans_lt (by have := room.cells;omega)) (fun _ _ => rfl)
  obtain ⟨u,ord,eu,h,tu,aux,fr⟩ := sort room tp keys count loc small
  obtain ⟨t,et,out,fr'⟩ := scan room small tu h
    ((frame eu sort_ok 240 (by decide)).trans keys)
    ((frame eu sort_ok 241 (by decide)).trans count)
    ((frame eu sort_ok 242 (by decide)).trans loc) aux
  have e : Exec main (execute save s) _ t := .seq eu et
  refine ⟨execute restore t,.seq (block_exec _ _) (.seq e (block_exec _ _)),
    ?_,saved e,fun x hx hy => (fr' _ hx).trans (fr _ hy)⟩
  apply tape_below (t:=execute restore t) out _ (fun _ _ => rfl)
  rw [List.length_map]
  exact room.above.trans_lt (by have := room.cells;omega)

theorem ticks_le (n : ℕ) : clocksUsed n ≤ 480*(n+1) := by
  by_cases hn : n=0
  · subst n;decide
  have := base_le (by omega : 0<n)
  have := Nat.log2_le_self n
  unfold clocksUsed sortTicks initTicks clocks
  omega

end WMI.GX.Net.Physical.Book.Link.Rank
