import WMI.GXInkStage

/-!
# Generating the ten-word activation table

Every row uses ordinary stores and advances a forward-map cursor,
a descriptor output cursor, and the first zero-plane word of the
packed support row. The output is a fixed-width array, not an oracle.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate
open WMI.RAM Rank Atlas
variable {b f p z w N i k : ℕ} {s t : State b} {rs : List Reg} {c : Cmd}

structure Cursor (s : State b) (f p z w N : ℕ) : Prop where
  one : s.reg 13 = word b 1
  ptr : s.reg 30 = word b f
  rest : s.reg 31 = word b N
  addr : s.reg 42 = word b p
  zero : s.reg 61 = word b z
  step : s.reg 66 = word b w

def move : List Op := [.alu .add 30 30 13,.alu .sub 31 31 13,.alu .add 61 61 66]
def save (rs : List Reg) := flush rs ++ move
def body (c : Cmd) (rs : List Reg) := Cmd.seq c (block (save rs))
def loop (c : Cmd) (rs : List Reg) := Cmd.loop 31 (body c rs)
def fee (k N : ℕ) := (k+25)*N+1

theorem endPtr (ptr : s.reg 42 = word b p) (one : s.reg 13 = word b 1) (rs : List Reg) :
    (execute (flush rs) s).reg 42 = word b (p+rs.length) := by
  induction rs generalizing s p with
  | nil => exact ptr
  | cons j js ih =>
    rw [flush,execute_cons,execute_cons,List.length_cons,show p+(js.length+1)=p+1+js.length by omega]
    refine ih ?_ one
    change Bin.eval .add (s.reg 42) (s.reg 13) = _
    rw [ptr,one,addWord]

theorem save_ok (cur : Cursor s f p z w (N+1)) (count : N+1 < 2^b)
    (size : rs.length = 10) (ok : 42 ∉ rs) (space : p+10 < 2^b) :
    let t := execute (save rs) s
    Written s t p rs ∧ Cursor t (f+1) (p+10) (z+w) w N := by
  unfold save
  rw [execute_append]
  let u := execute (flush rs) s
  have hit : Written s u p rs := flush_ok cur.addr cur.one ok (size.symm ▸ space)
  have one : u.reg 13 = word b 1 := (flush_regs _ _ _ (by decide)).trans cur.one
  have step : u.reg 66 = word b w := (flush_regs _ _ _ (by decide)).trans cur.step
  refine ⟨hit.keep rfl,one,?_,?_,?_,?_,step⟩
  · change Bin.eval .add (u.reg 30) (u.reg 13) = _
    rw [one,show u.reg 30 = word b f from (flush_regs _ _ _ (by decide)).trans cur.ptr,addWord]
  · change Bin.eval .sub (u.reg 31) (u.reg 13) = _
    rw [one,show u.reg 31 = word b (N+1) from (flush_regs _ _ _ (by decide)).trans cur.rest,
      dec count]
  · change u.reg 42 = _
    rw [←size]
    exact endPtr cur.addr cur.one _
  · change Bin.eval .add (u.reg 61) (u.reg 66) = _
    rw [step,show u.reg 61 = word b z from (flush_regs _ _ _ (by decide)).trans cur.zero,addWord]

def tmp (j : Reg) := Ink.transient j || decide (j.val=35 ∨ 44 ≤ j.val ∧ j.val ≤ 50)
def written (j : Reg) := tmp j || decide (j.val=30 ∨ j.val=31 ∨ j.val=42 ∨ j.val=61)

theorem Cursor.keep (cur : Cursor s f p z w N) (e : Exec c s k t) (h : check tmp c = true) :
    Cursor t f p z w N := by
  have fr := frame e h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals rw [fr _ (by decide)]
  all_goals first | exact cur.one | exact cur.ptr | exact cur.rest | exact cur.addr |
    exact cur.zero | exact cur.step

theorem emit (cur : Cursor s f p z w (N+1)) (count : N+1 < 2^b)
    (size : rs.length = 10) (ok : 42 ∉ rs) (space : p+10 < 2^b)
    (e : Exec c s k t) (h : check tmp c = true) (mem : t.mem = s.mem) :
    ∃ u, Exec (body c rs) s (k+23) u ∧ Written t u p rs ∧
      Cursor u (f+1) (p+10) (z+w) w N ∧ Frame s u p 10 := by
  have len : (save rs).length = 23 := by rw [save,List.length_append,flush_size,size];rfl
  obtain ⟨hit,next⟩ := save_ok (cur.keep e h) count size ok space
  refine ⟨_,.seq e (len ▸ block_exec (save rs) t),hit,next,?_⟩
  intro x hx
  rw [hit.frame _ (by rwa [size]),mem]

end WMI.GX.Net.Physical.Book.Link.Build.Plate
