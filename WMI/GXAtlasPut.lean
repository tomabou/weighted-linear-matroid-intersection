import WMI.GXAtlasWalk

/-!
# Bounded-size record writes on flat memory

The list of registers is fixed in the code. The same expander is used
for four-word coordinates and ten-word descriptors. Each field costs
one store and one increment; no tuple memory primitive is assumed.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM Rank
variable {b p : ℕ} {s t : State b} {rs : List Reg}

def flush : List Reg → List Op
  | [] => []
  | j::js => .store 42 j :: .alu .add 42 42 13 :: flush js

theorem flush_size (rs : List Reg) : (flush rs).length = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons j js ih => simp only [flush,List.length_cons,ih];omega

theorem flush_regs (rs : List Reg) (s : State b) (j : Reg) (hj : j ≠ 42) :
    (execute (flush rs) s).reg j = s.reg j := by
  induction rs generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [flush,execute_cons,execute_cons,ih]
    exact State.put_ne _ _ hj

structure Written (s t : State b) (p : ℕ) (rs : List Reg) : Prop where
  field : ∀ k j, rs[k]? = some j → t.mem (word b (p+k)) = s.reg j
  frame : Frame s t p rs.length

theorem flush_ok (ptr : s.reg 42 = word b p) (one : s.reg 13 = word b 1)
    (ok : 42 ∉ rs) (room : p+rs.length < 2^b) :
    Written s (execute (flush rs) s) p rs := by
  induction rs generalizing p s with
  | nil => exact ⟨by simp,fun _ _ => rfl⟩
  | cons i is ih =>
    rw [List.length_cons] at room
    let u := (s.write (s.reg 42) (s.reg i)).put 42 (Bin.eval .add (s.reg 42) (s.reg 13))
    have u42 : u.reg 42 = word b (p+1) := by
      change Bin.eval .add (s.reg 42) (s.reg 13) = _
      rw [ptr,one,addWord]
    have u13 : u.reg 13 = word b 1 := one
    have tail := ih u42 u13 (fun h => ok (List.mem_cons_of_mem _ h)) (by omega)
    have mem : u.mem = (s.write (word b p) (s.reg i)).mem := by
      change (s.write (s.reg 42) (s.reg i)).mem = _
      rw [ptr]
    change Written s (execute (flush is) u) p (i::is)
    constructor
    · intro k j hk
      cases k with
      | zero =>
        obtain rfl := Option.some.inj (show some i = some j from hk)
        rw [Nat.add_zero,tail.frame _ (by rw [word_exact (by omega : p < 2^b)];omega),
          mem,State.write_eq]
      | succ k =>
        have ne : j ≠ 42 := by
          intro h
          subst j
          exact ok (List.mem_of_getElem? hk)
        rw [show p+k.succ = p+1+k by omega,tail.field k j hk]
        exact State.put_ne _ _ ne
    · intro a ha
      rw [List.length_cons] at ha
      rw [tail.frame _ (by omega),mem,State.write_ne _ _ (by
        rintro rfl;rw [word_exact (by omega : p < 2^b)] at ha;omega)]

theorem Written.keep (h : Written s t p rs) {u : State b}
    (mem : u.mem = t.mem) : Written s u p rs := by
  constructor
  · intro k j hj;rw [mem,h.field _ _ hj]
  · intro z hz;rw [mem,h.frame _ hz]

end WMI.GX.Net.Physical.Book.Link.Build.Atlas
