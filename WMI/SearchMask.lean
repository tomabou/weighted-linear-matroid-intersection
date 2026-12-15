import WMI.Compiler
import WMI.FrozenSearch

/-!
# First caller of each packed target in the frozen traversal

One word of active target lanes per requested row and stripe. The input array is in
failed-return order, not vertex-number order. A fixed, width-independent
Word-RAM program overwrites each support word with its first-hit mask.
The output is related to all the crossing lists of one cut, including
arbitrary inherited markers, mate calls and private caps.

Theorems here charge the mask sweep only. The input hypotheses describe
the packed support array; computing it, enumerating set bits, and driving
the rest of the search are separate obligations.
-/
namespace WMI.Search.Mask

open WMI.RAM

variable {b : Nat}

/-- Registers 0: next word address, 1: rows remaining, 2: cumulative
mask, 3: union, 4: newly seen mask, 5: one. -/
def body : List Op :=
  [.load 3 0, .alu .bor 3 3 2, .alu .bxor 4 3 2, .store 0 4,
   .mov 2 3, .alu .add 0 0 5, .alu .sub 1 1 5]

def code : Cmd :=
  .seq (block [.lit 2 0, .lit 5 1]) (.loop 1 (block body))

def samples (s : State b) (lane : Fin b) (base : Nat) : Nat → List Bool
  | 0 => []
  | n+1 =>
    (s.mem (word b base)).val.testBit lane.val :: samples s lane (base+1) n

def hits (seen : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => (x && !seen) :: hits (x || seen) xs

def Outside (s t : State b) (base n : Nat) : Prop :=
  ∀ x : Word b, x.val < base ∨ base+n ≤ x.val → t.mem x = s.mem x

private theorem alu_bit (x y : Word b) (i : Fin b) :
    (Bin.eval .bxor (Bin.eval .bor x y) y).val.testBit i.val =
      (x.val.testBit i.val && !(y.val.testBit i.val)) := by
  simp [Bin.eval, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, i.isLt]
  cases x.val.testBit i.val <;> cases y.val.testBit i.val <;> rfl

private theorem body_spec (s : State b) (base n : Nat)
    (ptr : (s.reg 0).val = base) (count : (s.reg 1).val = n+1)
    (one : (s.reg 5).val = 1) (fit : base+1 < 2^b) :
    let u := execute body s
    (u.reg 0).val = base+1 ∧ (u.reg 1).val = n ∧ (u.reg 5).val = 1 ∧
    u.reg 6 = s.reg 6 ∧ u.reg 7 = s.reg 7 ∧ Outside s u base 1 ∧
    ∀ i : Fin b,
      (u.reg 2).val.testBit i.val =
        ((s.mem (word b base)).val.testBit i.val || (s.reg 2).val.testBit i.val) ∧
      (u.mem (word b base)).val.testBit i.val =
        ((s.mem (word b base)).val.testBit i.val && !(s.reg 2).val.testBit i.val) := by
  have addr : word b base = s.reg 0 := by rw [← ptr, word_round]
  have hn : n < 2^b := by have := (s.reg 1).isLt; omega
  dsimp only
  simp only [body, execute_cons, execute_nil, Op.exec]
  simp [State.put, State.write, addr, Outside] 
  refine ⟨?_, ?_, one, ?_, ?_⟩
  · simp [Bin.eval, ptr, one, Nat.mod_eq_of_lt fit]
  · simp only [Bin.eval, word_val, count, one]
    rw [show n+1+2^b-1 = n+2^b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hn]
  · intro x hx he
    subst x
    omega
  · intro i
    exact ⟨by simp [Bin.eval, Nat.testBit_or, Nat.testBit_mod_two_pow, i.isLt], alu_bit _ _ _⟩

private theorem samples_outside (s t : State b) (p n : Nat) (i : Fin b)
    (fit : p+n < 2^b) (frame : ∀ x : Word b, p ≤ x.val → t.mem x = s.mem x) :
    samples t i p n = samples s i p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hle : p ≤ (word b p).val := by rw [word_exact (by omega)]; exact Nat.le_refl _
    simp only [samples, frame _ hle]
    rw [ih (p+1) (by omega) (by intro x hx; apply frame; omega)]

private theorem sweep (s : State b) (base n : Nat)
    (ptr : (s.reg 0).val = base) (count : (s.reg 1).val = n)
    (one : (s.reg 5).val = 1) (fit : base+n < 2^b) :
    ∃ t, Exec (.loop 1 (block body)) s (9*n+1) t ∧ Outside s t base n ∧
      (t.reg 0).val = base+n ∧ (t.reg 5).val = 1 ∧ t.reg 6 = s.reg 6 ∧ t.reg 7 = s.reg 7 ∧
      ∀ i : Fin b, samples t i base n =
        hits ((s.reg 2).val.testBit i.val) (samples s i base n) := by
  induction n generalizing s base with
  | zero =>
    have h : s.reg 1 = word b 0 := by
      apply Fin.ext
      simp [count]
    exact ⟨s, .stop h, fun _ _ => rfl, ptr, one, rfl, rfl, fun _ => rfl⟩
  | succ n ih =>
    let u := execute body s
    have h : s.reg 1 ≠ word b 0 := by
      intro he
      rw [he] at count
      simp at count
    obtain ⟨ptr', count', one', h6, h7, frame, data⟩ := body_spec s base n ptr count one (by omega)
    obtain ⟨t, run, untouched, ptrT, oneT, h6T, h7T, out⟩ :=
      ih u (base+1) ptr' count' one' (by omega)
    refine ⟨t, ?_, ?_, by omega, oneT, h6T.trans h6, h7T.trans h7, ?_⟩
    · rw [show 9*(n+1)+1 = 1 + body.length + 1 + (9*n+1) by
        simp [body]; omega]
      exact .more h (block_exec _ _) run
    · intro x hx
      exact (untouched x (by omega)).trans (frame x (by omega))
    · intro i
      have hbase : (word b base).val = base := word_exact (by omega)
      have keep := untouched (word b base) (Or.inl (by omega))
      have after := samples_outside s u (base+1) n i (by omega)
        (fun x hx => frame x (Or.inr hx))
      rw [samples, samples, keep, out, after, hits]
      exact congr (congrArg List.cons (data i).2)
        (congrArg (fun x => hits x (samples s i (base+1) n)) (data i).1)

/-- Exact execution cost including loop exits and taken jumps. -/
theorem run_mask (s : State b) (base n : Nat) (width : 0 < b)
    (ptr : (s.reg 0).val = base) (count : (s.reg 1).val = n) (fit : base+n < 2^b) :
    ∃ t, Exec code s (9*n+3) t ∧ Outside s t base n ∧
      (t.reg 0).val = base+n ∧ (t.reg 5).val = 1 ∧ t.reg 6 = s.reg 6 ∧ t.reg 7 = s.reg 7 ∧
      ∀ i : Fin b, samples t i base n = hits false (samples s i base n) := by
  let u := execute [.lit 2 0, .lit 5 1] s
  have start : (u.reg 0).val = base ∧ (u.reg 1).val = n ∧ (u.reg 5).val = 1 ∧
      (u.reg 2).val = 0 := by
    have hw := Nat.one_lt_two_pow (Nat.ne_of_gt width)
    simp [u, Op.exec, State.put, ptr, count, Nat.mod_eq_of_lt hw]
  obtain ⟨t, ht, ho, ptrT, oneT, h6, h7, hm⟩ :=
    sweep u base n start.1 start.2.1 start.2.2.1 fit
  refine ⟨t, ?_, ho, ptrT, oneT, h6, h7, ?_⟩
  · rw [show 9*n+3 = 2+(9*n+1) by omega]
    exact .seq (block_exec _ _) ht
  · intro i
    have h := hm i
    rw [start.2.2.2, Nat.zero_testBit] at h
    rw [samples_outside s u base n i fit (by intros; rfl)] at h
    exact h

/-! Correct indexed decoding at all inherited boundaries. -/

def queries : List Packet → List Node
  | [] => []
  | .row r :: xs => r :: queries xs
  | .frame _ :: xs | .seed _ :: xs => queries xs

def decode (s : State b) (lane : Node → Fin b) (cols : Seen) (base : Nat) :
    List Packet → List Token
  | [] => []
  | .frame e :: xs => .keep e :: decode s lane cols base xs
  | .seed v :: xs => .plain v :: decode s lane cols base xs
  | .row _ :: xs =>
    ((cols.filter (fun x => (s.mem (word b base)).val.testBit (lane x).val)).map .cross) ++
      decode s lane cols (base+1) xs

/-- For each lane, read the corresponding column in chronological order.
This relation does not assume a particular layout of inactive lanes. -/
def Input (s : State b) (lane : Node → Fin b) (cols : Seen) (base : Nat)
    (support : Support) (xs : List Packet) : Prop :=
  ∀ x ∈ cols, samples s (lane x) base (queries xs).length =
    (queries xs).map (fun r => support r x)

def Output (s : State b) (lane : Node → Fin b) (cols : Seen) (base : Nat)
    (support : Support) (xs : List Packet) (prior : Seen) : Prop :=
  ∀ x ∈ cols, samples s (lane x) base (queries xs).length =
    hits (prior.any (fun r => support r x)) ((queries xs).map (fun r => support r x))

theorem decode_first (s : State b) (lane : Node → Fin b) (cols : Seen) (base : Nat)
    (support : Support) (xs : List Packet) (prior : Seen)
    (out : Output s lane cols base support xs prior) :
    decode s lane cols base xs = firstRows cols support prior xs := by
  induction xs generalizing base prior with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | frame | seed =>
      simp only [decode, firstRows]
      rw [ih base prior out]
    | row r =>
      unfold Output at out
      simp only [queries, List.length_cons, samples, List.map_cons, hits, List.cons.injEq] at out
      have tail : Output s lane cols (base+1) support xs (r :: prior) := by
        intro x hx
        exact (out x hx).2
      have fresh : cols.filter (fun x => (s.mem (word b base)).val.testBit (lane x).val) =
          (table cols support r).filter (fun x => !(prior.any (fun j => support j x))) := by
        unfold table
        rw [List.filter_filter]
        apply List.filter_congr
        intro x hx
        rw [(out x hx).1, Bool.and_comm]
      simp only [decode, firstRows]
      rw [fresh, ih _ _ tail]

/-- Whole flat ISA first-hit kernel: inputs in memory at base `s.reg 0`
and #query rows in `s.reg 1`. Count includes halt. -/
theorem program_first (s : State b) (lane : Node → Fin b) (cols : Seen) (base : Nat)
    (support : Support) (xs : List Packet)
    (hw : 0 < b) (textFit : code.span < 2^b)
    (ptr : (s.reg 0).val = base) (count : (s.reg 1).val = (queries xs).length)
    (fit : base + (queries xs).length < 2^b) (input : Input s lane cols base support xs) :
    ∃ t, run (compile code) (9*(queries xs).length+4) (word b 0) s = some t ∧
        Outside s t base (queries xs).length ∧
        decode t lane cols base xs = firstRows cols support [] xs := by
  obtain ⟨t, h, outside, _, _, _, _, hits'⟩ := run_mask s base _ hw ptr count fit
  refine ⟨t, h.run_compile textFit, outside, decode_first _ _ _ _ _ _ _ ?_⟩
  intro x hx
  rw [hits', input x hx]
  rfl

/-- Replacing the mathematical first-hit filter by a compiled packed
ISA sweep preserves the capped epoch. Only the sweep is charged here. -/
theorem program_cut (s : State b) (lane : Node → Fin b) (cols : Seen) (base : Nat)
    (support : Support) (caps : Budget) (p : Skeleton) (tab : Low) (h l : Seen)
    (nd : cols.Nodup) (hw : 0 < b) (textFit : code.span < 2^b)
    (ptr : (s.reg 0).val = base)
    (xs : List Packet) (hx : xs = walk id Packet.cost p h caps (fun _ _ => []))
    (count : (s.reg 1).val = (queries xs).length)
    (fit : base + (queries xs).length < 2^b)
    (input : Input s lane cols base support xs) :
    ∃ t, run (compile code) (9*(queries xs).length+4) (word b 0) s = some t ∧
      commit caps (clip total caps (lowerPass tab l caps (decode t lane cols base xs))) =
        commit caps (direct tab (materialize (table cols support) p) h l).2.1 := by
  obtain ⟨t, ht, _, eq⟩ :=
    program_first s lane cols base support xs hw textFit ptr count fit input
  refine ⟨t, ht, ?_⟩
  rw [eq, hx]
  change commit caps (scheduleRows caps p tab cols support h l) = _
  rw [scheduleRows_exact _ _ _ _ _ nd, commit_clip]

/-! Several packed stripes in one fixed loop. The private row count
is in register 7, number of stripes in register 6, base in register 0.
A stripe consists of one contiguous word per row, with up to b targets. -/

def stripe : Cmd :=
  .seq (.op (.mov 1 7)) (.seq code (.op (.alu .sub 6 6 5)))

def rectangle : Cmd := .loop 6 stripe

private theorem samples_internal (s t : State b) (p n : Nat) (i : Fin b)
    (fit : p+n < 2^b)
    (frame : ∀ x : Word b, p ≤ x.val → x.val < p+n → t.mem x = s.mem x) :
    samples t i p n = samples s i p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h : (word b p).val = p := word_exact (by omega)
    simp only [samples, frame _ (by omega : p ≤ (word b p).val) (by omega)]
    rw [ih (p+1) (by omega) (by intro x hx hx'; apply frame <;> omega)]

private theorem run_stripe (s : State b) (base n k : Nat) (hw : 0 < b)
    (ptr : (s.reg 0).val = base) (rows : (s.reg 7).val = n)
    (stripes : (s.reg 6).val = k+1) (fit : base+n < 2^b) :
    ∃ t, Exec stripe s (9*n+5) t ∧ Outside s t base n ∧
      (t.reg 0).val = base+n ∧ (t.reg 6).val = k ∧ (t.reg 7).val = n ∧
      ∀ i : Fin b, samples t i base n = hits false (samples s i base n) := by
  let u := (Op.mov 1 7).exec s
  have pu : (u.reg 0).val = base := ptr
  have ru : (u.reg 1).val = n := rows
  obtain ⟨v, run, frame, hv, one, h6, h7, hm⟩ := run_mask u base n hw pu ru fit
  let t := (Op.alu .sub 6 6 5).exec v
  refine ⟨t, ?_, frame, hv, ?_, ?_, ?_⟩
  · rw [show 9*n+5 = 1 + (9*n+3 + 1) by omega]
    exact .seq .op (.seq run .op)
  · have hk : k < 2^b := by have := (s.reg 6).isLt; omega
    have hv6 : (v.reg 6).val = k+1 := by rw [h6]; exact stripes
    change (word b ((v.reg 6).val + 2^b - (v.reg 5).val)).val = k
    rw [word_val, hv6, one, show k+1+2^b-1 = k+2^b by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · change (v.reg 7).val = n
    rw [h7]
    exact rows
  · intro i
    rw [samples_outside v t base n i fit (by intros; rfl), hm,
        samples_outside s u base n i fit (by intros; rfl)]

theorem run_rectangle (s : State b) (base n k : Nat) (hw : 0 < b)
    (ptr : (s.reg 0).val = base) (rows : (s.reg 7).val = n)
    (stripes : (s.reg 6).val = k) (fit : base+k*n < 2^b) :
    ∃ t, Exec rectangle s (k*(9*n+7)+1) t ∧ Outside s t base (k*n) ∧
      ∀ j < k, ∀ i : Fin b,
        samples t i (base+j*n) n = hits false (samples s i (base+j*n) n) := by
  induction k generalizing s base with
  | zero =>
    have h : s.reg 6 = word b 0 := by apply Fin.ext; simp [stripes]
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨s, .stop h, fun _ _ => rfl, by intros; omega⟩
  | succ k ih =>
    rw [Nat.succ_mul] at fit
    have h : s.reg 6 ≠ word b 0 := by intro e; rw [e] at stripes; simp at stripes
    obtain ⟨u, run, frame, pu, ku, nu, head⟩ :=
      run_stripe s base n k hw ptr rows stripes (by omega)
    obtain ⟨t, run', frame', tail⟩ := ih u (base+n) pu nu ku (by omega)
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [show (k+1)*(9*n+7)+1 = 1+(9*n+5)+1+(k*(9*n+7)+1) by
        rw [Nat.succ_mul]; omega]
      exact .more h run run'
    · rw [Nat.succ_mul]
      intro x hx
      exact (frame' x (by omega)).trans (frame x (by omega))
    · intro j hj i
      cases j with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero]
        rw [samples_internal u t base n i (by omega)
             (fun x _ hx => frame' x (Or.inl hx)), head]
      | succ j =>
        have hle := Nat.mul_le_mul_right n (show j+1 ≤ k by omega)
        rw [Nat.succ_mul] at hle
        rw [show base+(j+1)*n = base+n+j*n by rw [Nat.succ_mul]; omega]
        rw [tail j (by omega) i, samples_outside s u _ n i (by omega)
          (fun x hx => frame x (Or.inr (by omega)))]

def decodeBlocks (stripeBase : Node → Nat) (s : State b) (lane : Node → Fin b) (cols : Seen) (base : Nat) :
    List Packet → List Token
  | [] => []
  | .frame e :: xs => .keep e :: decodeBlocks stripeBase s lane cols base xs
  | .seed v :: xs => .plain v :: decodeBlocks stripeBase s lane cols base xs
  | .row _ :: xs =>
    ((cols.filter (fun x => (s.mem (word b (stripeBase x + base))).val.testBit (lane x).val)).map .cross) ++
      decodeBlocks stripeBase s lane cols (base+1) xs

theorem decode_blocks (stripeBase : Node → Nat) (s : State b) (lane : Node → Fin b) (cols : Seen) (base : Nat)
    (support : Support) (xs : List Packet) (prior : Seen)
    (out : ∀ x ∈ cols, samples s (lane x) (stripeBase x + base) (queries xs).length =
    hits (prior.any (fun r => support r x)) ((queries xs).map (fun r => support r x))) :
    decodeBlocks stripeBase s lane cols base xs = firstRows cols support prior xs := by
  induction xs generalizing base prior with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | frame | seed =>
      simp only [decodeBlocks, firstRows]
      rw [ih base prior out]
    | row r =>
      simp only [queries, List.length_cons, samples, List.map_cons, hits, List.cons.injEq] at out
      have tail : ∀ x ∈ cols, samples s (lane x) (stripeBase x + (base+1)) (queries xs).length =
          hits ((r :: prior).any (fun j => support j x))
            ((queries xs).map (fun j => support j x)) := by
        intro x hx
        exact (out x hx).2
      have fresh : cols.filter (fun x => (s.mem (word b (stripeBase x + base))).val.testBit (lane x).val) =
          (table cols support r).filter (fun x => !(prior.any (fun j => support j x))) := by
        unfold table
        rw [List.filter_filter]
        apply List.filter_congr
        intro x hx
        rw [(out x hx).1, Bool.and_comm]
      simp only [decodeBlocks, firstRows]
      rw [fresh, ih _ _ tail]

/-- All packed column stripes, no restriction that the target count be
at most one word. The stream and columns may contain arbitrary holes.
The indices `chunk` and `lane` need only represent the specified active
support, not the unused padding. -/
theorem rectangle_cut (s : State b) (lane : Node → Fin b) (chunk : Node → Nat)
    (cols : Seen) (base k : Nat)
    (support : Support) (caps : Budget) (p : Skeleton) (tab : Low) (h l : Seen)
    (nd : cols.Nodup) (hw : 0 < b) (textFit : rectangle.span < 2^b)
    (ptr : (s.reg 0).val = base)
    (xs : List Packet) (hx : xs = walk id Packet.cost p h caps (fun _ _ => []))
    (rows : (s.reg 7).val = (queries xs).length)
    (stripes : (s.reg 6).val = k)
    (fit : base + k*(queries xs).length < 2^b)
    (rangeChunk : ∀ x ∈ cols, chunk x < k)
    (input : ∀ x ∈ cols,
      samples s (lane x) (base+chunk x*(queries xs).length) (queries xs).length =
        (queries xs).map (fun r => support r x)) :
    ∃ t, run (compile rectangle) (k*(9*(queries xs).length+7)+2) (word b 0) s = some t ∧
      Outside s t base (k*(queries xs).length) ∧
      commit caps (clip total caps (lowerPass tab l caps
        (decodeBlocks (fun x => base+chunk x*(queries xs).length) t lane cols 0 xs))) =
        commit caps (direct tab (materialize (table cols support) p) h l).2.1 := by
  obtain ⟨t, run, frame, masks⟩ := run_rectangle s base _ k hw ptr rows stripes fit
  refine ⟨t, run.run_compile textFit, frame, ?_⟩
  rw [decode_blocks _ _ _ _ _ support xs []]
  · rw [hx]
    change commit caps (scheduleRows caps p tab cols support h l) = _
    rw [scheduleRows_exact _ _ _ _ _ nd, commit_clip]
  · intro x hx'
    rw [Nat.add_zero, masks _ (rangeChunk x hx'), input x hx']
    rfl

end WMI.Search.Mask

