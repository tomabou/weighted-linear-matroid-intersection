import WMI.GXRankABI

/-!
# Loading the ranking workspace from the signed key tape

The loop constructs the identity permutation and dense key array
from the priority fields of the actual four-word records. All data
outside those two destination intervals is framed.
-/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix WMI.Packed.Rows

variable {b p a q n i : ℕ} {s t : State b} {es : List Adjust.Entry} {e : Adjust.Entry}

def openTape : List Op := [.mov 63 240,.mov 64 241,.mov 65 132,.mov 66 135,.lit 67 0,
                          .lit 68 1,.lit 69 4]
def copyOne : List Op := [.alu .add 70 63 68,.load 70 70,.store 65 67,.store 66 70,
  .alu .add 63 63 69,.alu .sub 64 64 68,.alu .add 65 65 68,.alu .add 66 66 68,
  .alu .add 67 67 68]
def stage := Cmd.seq (block openTape) (.loop 64 (block copyOne))

structure Reading (s : State b) (a n p q i : ℕ) : Prop where
  fromTape : s.reg 63 = word b a
  count : s.reg 64 = word b n
  order : s.reg 65 = word b p
  keys : s.reg 66 = word b q
  index : s.reg 67 = word b i
  one : s.reg 68 = word b 1
  four : s.reg 69 = word b 4

def Fields (s : State b) (p q i : ℕ) (es : List Adjust.Entry) :=
  ∀ j : Fin es.length, s.mem (word b (p+j.val)) = word b (i+j.val) ∧
    s.mem (word b (q+j.val)) = word b es[j].key.t

def Outside (s t : State b) (p q n : ℕ) :=
  ∀ x : Word b, (x.val < p ∨ p+n ≤ x.val) → (x.val < q ∨ q+n ≤ x.val) → t.mem x = s.mem x

theorem tape_at (h : Adjust.Tape s a es) (j : Fin es.length) :
    Adjust.At s (a+4*j.val) es[j] := by
  induction es generalizing a with
  | nil => exact Fin.elim0 j
  | cons e es ih =>
    obtain ⟨j,hj⟩ := j
    cases j with
    | zero => exact h.1
    | succ j =>
      dsimp only
      rw [show a+4*(j+1)=a+4+4*j by omega]
      exact ih h.2 ⟨j,Nat.lt_of_succ_lt_succ hj⟩

theorem build_tape (h : ∀ j : Fin es.length, Adjust.At s (a+4*j.val) es[j]) :
    Adjust.Tape s a es := by
  induction es generalizing a with
  | nil => trivial
  | cons e es ih =>
    refine ⟨h ⟨0,Nat.succ_pos _⟩,ih ?_⟩
    intro j
    have hh := h ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
    rw [show a+4*(j.val+1)=a+4+4*j.val by omega] at hh
    exact hh

theorem tape_below (h : Adjust.Tape s a es) (fit : a+4*es.length < 2^b)
    (fr : ∀ x : Word b, x.val < a+4*es.length → t.mem x = s.mem x) :
    Adjust.Tape t a es := by
  apply build_tape
  intro j
  have hj := j.isLt
  have old := tape_at h j
  refine ⟨?_,?_,?_,?_⟩ <;> rw [fr _ (by rw [word_exact (by omega)];omega)]
  · exact old.price
  · exact old.priority
  · exact old.distance
  · exact old.edited

theorem Reading.next (h : Reading s a (n+1) p q i) (hn : n+1 < 2^b) :
    Reading (execute copyOne s) (a+4) n (p+1) (q+1) (i+1) := by
  refine ⟨?_,?_,?_,?_,?_,h.one,h.four⟩
  · change Bin.eval .add (s.reg 63) (s.reg 69) = _
    rw [h.fromTape,h.four,addWord]
  · change Bin.eval .sub (s.reg 64) (s.reg 68) = _
    rw [h.count,h.one,dec hn]
  · change Bin.eval .add (s.reg 65) (s.reg 68) = _
    rw [h.order,h.one,addWord]
  · change Bin.eval .add (s.reg 66) (s.reg 68) = _
    rw [h.keys,h.one,addWord]
  · change Bin.eval .add (s.reg 67) (s.reg 68) = _
    rw [h.index,h.one,addWord]

theorem Reading.cells (h : Reading s a n p q i) (old : Adjust.At s a e) :
    (execute copyOne s).mem =
      ((s.write (word b p) (word b i)).write (word b q) (word b e.key.t)).mem := by
  have he : s.mem (word b (a+1)) = word b e.key.t := by rw [←old.priority,word_round]
  change ((s.write (s.reg 65) (s.reg 67)).write (s.reg 66)
    (s.mem (Bin.eval .add (s.reg 63) (s.reg 68)))).mem = _
  rw [h.order,h.index,h.keys,h.fromTape,h.one,addWord,he]

theorem read_all (h : Reading s a es.length p q i) (tape : Adjust.Tape s a es)
    (low : a+4*es.length ≤ p) (sep : p+es.length ≤ q) (cap : q+es.length < 2^b) :
    ∃ t, Exec (.loop 64 (block copyOne)) s (11*es.length+1) t ∧
      Fields t p q i es ∧ Outside s t p q es.length := by
  induction es generalizing p q a i s with
  | nil => exact ⟨s,.stop h.count,fun j => Fin.elim0 j,fun _ _ _ => rfl⟩
  | cons e es ih =>
    rw [List.length_cons] at h low sep cap
    have ne : s.reg 64 ≠ word b 0 := h.count.symm ▸ nonzero (by omega : es.length+1 < 2^b)
      (Nat.succ_pos _)
    let u := execute copyOne s
    have cells := h.cells tape.1
    have fm (x : Word b) (hx : x.val ≠ p) (hy : x.val ≠ q) : u.mem x = s.mem x := by
      change (execute copyOne s).mem x = _
      rw [cells,State.write_ne,State.write_ne]
      · intro he;rw [he,word_exact (by omega)] at hx;contradiction
      · intro he;rw [he,word_exact (by omega)] at hy;contradiction
    have tail : Adjust.Tape u (a+4) es :=
      tape_below tape.2 (by omega) (fun x hx => fm _ (by omega) (by omega))
    obtain ⟨t,et,ht,fr⟩ := ih (h.next (by omega)) tail (by omega) (by omega) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [List.length_cons,show 11*(es.length+1)+1 = 1+copyOne.length+1+(11*es.length+1) by
        have : copyOne.length = 9 := rfl;omega]
      exact .more ne (block_exec _ _) et
    · rintro ⟨j,hj⟩
      cases j with
      | zero =>
        change t.mem (word b p) = word b i ∧ t.mem (word b q) = word b e.key.t
        have ff (x : Word b) (hx : x.val = p ∨ x.val = q) :
            t.mem x = (execute copyOne s).mem x := fr x (by omega) (by omega)
        rw [ff _ (by rw [word_exact (by omega)];omega),ff _ (by rw [word_exact (by omega)];omega),
          cells,State.write_eq,State.write_ne,State.write_eq]
        · exact ⟨rfl,rfl⟩
        · rw [ne_eq,Fin.ext_iff,word_exact (by omega),word_exact (by omega)]
          omega
      | succ j =>
        have h' := ht ⟨j,Nat.lt_of_succ_lt_succ hj⟩
        dsimp only at h'
        rw [show p+1+j=p+(j+1) by omega,show q+1+j=q+(j+1) by omega,
          show i+1+j=i+(j+1) by omega] at h'
        exact h'
    · intro x hx hy
      rw [List.length_cons] at hx hy
      exact (fr _ (by omega) (by omega)).trans (fm x (by omega) (by omega))

end WMI.GX.Net.Physical.Book.Link.Rank
