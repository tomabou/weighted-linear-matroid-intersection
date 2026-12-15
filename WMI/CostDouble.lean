import WMI.CostStep
import WMI.Adjust

/-!
# In-place Double for all permanent pairs

The immutable tape holds signed-magnitude scaled objectives. Two other
tapes hold the two's-complement current prefixes and the matching bits.
The endpoint tape interleaves the two orientations, four words each, in
the format of WMI.Adjust. The separate singleton copies, basis indices,
pivots and Hungarian controller are not implemented by this pass.
-/
namespace WMI.Cost.Double
open WMI.RAM WMI.GX WMI.Contract
variable {b n i j : ℕ} {s t : State b}

structure Layout where
  obj : ℕ
  wt : ℕ
  flag : ℕ
  key : ℕ

structure Room (P : Layout) (b n : ℕ) : Prop where
  obj : P.obj + n ≤ P.wt
  wt : P.wt + n ≤ P.flag
  flag : P.flag + n ≤ P.key
  key : P.key + 8*n < 2^b

variable {P : Layout}

structure Item where
  x : ℤ
  l : Key
  r : Key
  m : Bool

def Item.left (u : Item) : Key := ⟨2*u.l.p+1,1,false⟩
def Item.right (u : Item) : Key := ⟨2*u.r.p-1,0,false⟩

variable {u : Item}

structure Input (s : State b) (P : Layout) (i j : ℕ) (u : Item) : Prop where
  objective : (s.mem (word b (P.obj+j))).val = encodeInt u.x
  weight : s.mem (word b (P.wt+j)) = Signed.enc b (signedPrefix u.x (i+1))
  matched : s.mem (word b (P.flag+j)) = word b u.m.toNat
  lp : s.mem (word b (P.key+8*j)) = Signed.enc b u.l.p
  rp : s.mem (word b (P.key+8*j+4)) = Signed.enc b u.r.p
  valid : PairOK u.m (signedPrefix u.x (i+1)) u.l u.r
  fitW : Signed.Fits b (signedPrefix u.x i)
  fitL : Signed.Fits b u.left.p
  fitR : Signed.Fits b u.right.p

structure Output (s : State b) (P : Layout) (i j : ℕ) (u : Item) : Prop where
  weight : s.mem (word b (P.wt+j)) = Signed.enc b (signedPrefix u.x i)
  matched : s.mem (word b (P.flag+j)) = word b 0
  left : Adjust.At s (P.key+8*j) ⟨u.left,0⟩
  right : Adjust.At s (P.key+8*j+4) ⟨u.right,0⟩
  valid : PairOK false (signedPrefix u.x i) u.left u.right
  fitW : Signed.Fits b (signedPrefix u.x i)

structure Ready (s : State b) (P : Layout) (i j n : ℕ) : Prop where
  remaining : s.reg 171 = word b (n-j)
  weight : s.reg 172 = word b (P.wt+j)
  flag : s.reg 173 = word b (P.flag+j)
  key : s.reg 174 = word b (P.key+8*j)
  objective : s.reg 209 = word b (P.obj+j)
  bit : (s.reg 210).val = i
  one : s.reg 175 = word b 1
  four : s.reg 176 = word b 4
  zero : s.reg 177 = word b 0

def setup : List Op := [.lit 175 1, .lit 176 4, .lit 177 0]

def fetch : List Op :=
  [.load 220 172, .load 223 173, .load 221 174, .alu .add 178 174 176, .load 222 178]

/-- The endpoint cursor advances by one after each of eight stores. -/
def save : List Op :=
  [.store 172 220, .store 173 223,
   .store 174 221, .alu .add 174 174 175,
   .store 174 175, .alu .add 174 174 175,
   .store 174 177, .alu .add 174 174 175,
   .store 174 177, .alu .add 174 174 175,
   .store 174 222, .alu .add 174 174 175,
   .store 174 177, .alu .add 174 174 175,
   .store 174 177, .alu .add 174 174 175,
   .store 174 177, .alu .add 174 174 175,
   .alu .add 172 172 175, .alu .add 173 173 175,
   .alu .add 209 209 175, .alu .sub 171 171 175]

def body := Cmd.seq (block fetch) (.seq Step.pairCode (block save))
def code := Cmd.seq (block setup) (.loop 171 body)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

theorem load (h : Input s P i j u) (a : Ready s P i j n) :
    Signed.Pair (execute fetch s) u.l u.r (signedPrefix u.x (i+1)) u.m := by
  constructor
  · change s.mem (s.reg 172) = _; rw [a.weight,h.weight]
  · change s.mem (s.reg 174) = _; rw [a.key,h.lp]
  · change s.mem (Bin.eval .add (s.reg 174) (s.reg 176)) = _
    rw [a.key,a.four,add,h.rp]
  · change s.mem (s.reg 173) = _; rw [a.flag,h.matched]

/-- A register-level version of the pair kernel preserving all pointer
registers needed by the outer loop. -/
def compute (s : State b) := execute Signed.double (execute Step.extract (execute fetch s))

theorem compute_correct (h : Input s P i j u) (a : Ready s P i j n)
    (hb : 1 < b) (hi : i < b) :
    Ready (compute s) P i j n ∧
    Signed.Pair (compute s) u.left u.right (signedPrefix u.x i) false ∧
    PairOK false (signedPrefix u.x i) u.left u.right := by
  let v := execute fetch s
  let z := execute Step.extract v
  have hs : Signed.Pair v u.l u.r (signedPrefix u.x (i+1)) u.m := load h a
  have hpair : Signed.Pair z u.l u.r (signedPrefix u.x (i+1)) u.m :=
    ⟨hs.wt, hs.lp, hs.rp, hs.matched⟩
  have hc : (v.mem (v.reg 209)).val = encodeInt u.x := by
    change (s.mem (s.reg 209)).val = _
    rw [a.objective, h.objective]
  have hd : z.reg 224 = Signed.enc b (Reference.signedBit u.x i) :=
    Step.extract_exact hb hi (s := v) a.bit hc
  have hw : Signed.Fits b (2*signedPrefix u.x (i+1) + Reference.signedBit u.x i) := by
    rw [signed_step]
    exact h.fitW
  obtain ⟨_,_,hpair',ho,_⟩ := Signed.double_exact hpair hd h.valid
    (signedBit_range _ _) hw h.fitL h.fitR
  rw [signed_step] at hpair' ho
  exact ⟨⟨a.remaining,a.weight,a.flag,a.key,a.objective,a.bit,a.one,a.four,a.zero⟩,hpair',ho⟩

/-- Exact address-level meaning of the ten writes. -/
def written (s : State b) (P : Layout) (j : ℕ) (z : Word b) :=
  let k := P.key + 8*j
  if z = word b (k+7) then word b 0 else
  if z = word b (k+6) then word b 0 else
  if z = word b (k+5) then word b 0 else
  if z = word b (k+4) then s.reg 222 else
  if z = word b (k+3) then word b 0 else
  if z = word b (k+2) then word b 0 else
  if z = word b (k+1) then word b 1 else
  if z = word b k then s.reg 221 else
  if z = word b (P.flag+j) then s.reg 223 else
  if z = word b (P.wt+j) then s.reg 220 else s.mem z

private def bump (s : State b) : ℕ → Word b
  | 0 => s.reg 174
  | k+1 => Bin.eval .add (bump s k) (s.reg 175)

private theorem bump_eq (a : Ready s P i j n) (k : ℕ) :
    bump s k = word b (P.key+8*j+k) := by
  induction k with
  | zero => exact a.key
  | succ k ih => rw [bump,ih,a.one,add,Nat.add_assoc]

theorem save_mem (a : Ready s P i j n) (z : Word b) :
    (execute save s).mem z = written s P j z := by
  change (if z = bump s 7 then s.reg 177 else
    if z = bump s 6 then s.reg 177 else
    if z = bump s 5 then s.reg 177 else
    if z = bump s 4 then s.reg 222 else
    if z = bump s 3 then s.reg 177 else
    if z = bump s 2 then s.reg 177 else
    if z = bump s 1 then s.reg 175 else
    if z = bump s 0 then s.reg 221 else
    if z = s.reg 173 then s.reg 223 else
    if z = s.reg 172 then s.reg 220 else s.mem z) = _
  simp only [bump_eq a, a.zero, a.one, a.flag, a.weight, written, Nat.add_zero]

theorem advance (a : Ready s P i j n) (hj : j < n) (hf : n < 2^b) :
    Ready (execute save s) P i (j+1) n := by
  refine ⟨?_,?_,?_,?_,?_,a.bit,a.one,a.four,a.zero⟩
  · change Bin.eval .sub (s.reg 171) (s.reg 175) = _
    rw [a.one]
    have hc : (s.reg 171).val = n-j-1+1 := by
      rw [a.remaining,word_exact (by omega)]
      omega
    apply Fin.ext
    rw [Digit.dec hc,word_exact (by omega)]
    omega
  · change Bin.eval .add (s.reg 172) (s.reg 175) = _
    rw [a.weight,a.one,add,Nat.add_assoc]
  · change Bin.eval .add (s.reg 173) (s.reg 175) = _
    rw [a.flag,a.one,add,Nat.add_assoc]
  · change bump s 8 = _
    rw [bump_eq a, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  · change Bin.eval .add (s.reg 209) (s.reg 175) = _
    rw [a.objective,a.one,add,Nat.add_assoc]

variable {k : ℕ}

theorem Room.space (h : Room P b n) : n < 2^b := by have := h.key; omega

theorem save_spec (a : Ready s P i j n) (z : ℕ) (hz : z < 2^b)
    (room : Room P b n) (hj : j < n) :
    (execute save s).mem (word b z) =
      if z = P.key+8*j+7 then word b 0 else
      if z = P.key+8*j+6 then word b 0 else
      if z = P.key+8*j+5 then word b 0 else
      if z = P.key+8*j+4 then s.reg 222 else
      if z = P.key+8*j+3 then word b 0 else
      if z = P.key+8*j+2 then word b 0 else
      if z = P.key+8*j+1 then word b 1 else
      if z = P.key+8*j then s.reg 221 else
      if z = P.flag+j then s.reg 223 else
      if z = P.wt+j then s.reg 220 else s.mem (word b z) := by
  obtain ⟨_,_,_,_⟩ := room
  rw [save_mem a]
  simp (disch := omega) only [written, Fin.ext_iff, word_exact]

/-- A single committed record changes none of the other input, output,
or external cells. -/
def Frame (s t : State b) (P : Layout) (j : ℕ) : Prop :=
  ∀ z : Word b, z.val ≠ P.wt+j → z.val ≠ P.flag+j →
    (z.val < P.key+8*j ∨ P.key+8*j+8 ≤ z.val) → t.mem z = s.mem z

theorem save_frame (a : Ready s P i j n) (room : Room P b n) (hj : j < n) :
    Frame s (execute save s) P j := by
  intro z h₁ h₂ h₃
  have h := save_spec a z.val z.isLt room hj
  rw [word_round] at h
  simpa (disch := omega) only [ite_eq_right] using h

theorem store_pair (a : Ready s P i j n) (room : Room P b n) (hj : j < n)
    (hp : Signed.Pair s u.left u.right (signedPrefix u.x i) false)
    (hv : PairOK false (signedPrefix u.x i) u.left u.right)
    (fw : Signed.Fits b (signedPrefix u.x i))
    (fl : Signed.Fits b u.left.p) (fr : Signed.Fits b u.right.p) :
    Output (execute save s) P i j u := by
  have hi := room.wt
  have hf := room.flag
  have hk := room.key
  have hone : 1 < 2^b := by omega
  refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,hv,fw⟩
  all_goals
    rw [save_spec a _ (by omega) room hj]
    simp (disch := omega) only [ite_true, ite_eq_right, hp.wt, hp.matched, hp.lp, hp.rp,
      Signed.exact_decode fl, Signed.exact_decode fr, word_exact]
  all_goals rfl

theorem Frame.obj (h : Frame s t P j) (room : Room P b n) (hj : j < n) (hk : k < n) :
    t.mem (word b (P.obj+k)) = s.mem (word b (P.obj+k)) := by
  obtain ⟨_,_,_,_⟩ := room
  apply h <;> rw [word_exact (by omega)] <;> omega

theorem Frame.wt (h : Frame s t P j) (room : Room P b n) (hj : j < n) (hk : k < n)
    (hne : k ≠ j) :
    t.mem (word b (P.wt+k)) = s.mem (word b (P.wt+k)) := by
  obtain ⟨_,_,_,_⟩ := room
  apply h <;> rw [word_exact (by omega)] <;> omega

theorem Frame.flag (h : Frame s t P j) (room : Room P b n) (hj : j < n) (hk : k < n)
    (hne : k ≠ j) :
    t.mem (word b (P.flag+k)) = s.mem (word b (P.flag+k)) := by
  obtain ⟨_,_,_,_⟩ := room
  apply h <;> rw [word_exact (by omega)] <;> omega

theorem Frame.key (h : Frame s t P j) (room : Room P b n) (hj : j < n) (hk : k < n)
    (hne : k ≠ j) {z : ℕ} (hl : P.key+8*k ≤ z) (hu : z < P.key+8*k+8) :
    t.mem (word b z) = s.mem (word b z) := by
  obtain ⟨_,_,_,_⟩ := room
  apply h <;> rw [word_exact (by omega)] <;> omega

theorem Input.keep (h : Input s P i k u) (f : Frame s t P j)
    (room : Room P b n) (hj : j < n) (hk : k < n) (hne : k ≠ j) : Input t P i k u := by
  refine ⟨?_,?_,?_,?_,?_,h.valid,h.fitW,h.fitL,h.fitR⟩
  · rw [f.obj room hj hk,h.objective]
  · rw [f.wt room hj hk hne,h.weight]
  · rw [f.flag room hj hk hne,h.matched]
  · rw [f.key room hj hk hne le_rfl (by omega),h.lp]
  · rw [f.key room hj hk hne (by omega) (by omega),h.rp]

theorem Frame.endpoint (h : Frame s t P j) (room : Room P b n) (hj : j < n) (hk : k < n)
    (hne : k ≠ j) {z : ℕ} (hl : P.key+8*k ≤ z) (hu : z+4 ≤ P.key+8*k+8)
    {v : Adjust.Entry} (ha : Adjust.At s z v) : Adjust.At t z v := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.key room hj hk hne hl (by omega),ha.price]
  · rw [h.key room hj hk hne (by omega) (by omega),ha.priority]
  · rw [h.key room hj hk hne (by omega) (by omega),ha.distance]
  · rw [h.key room hj hk hne (by omega) (by omega),ha.edited]

theorem Output.keep (h : Output s P i k u) (f : Frame s t P j)
    (room : Room P b n) (hj : j < n) (hk : k < n) (hne : k ≠ j) : Output t P i k u := by
  refine ⟨?_,?_,?_,?_,h.valid,h.fitW⟩
  · rw [f.wt room hj hk hne,h.weight]
  · rw [f.flag room hj hk hne,h.matched]
  · exact f.endpoint room hj hk hne le_rfl (by omega) h.left
  · exact f.endpoint room hj hk hne (by omega) (by omega) h.right


/-- Frame for the complete pass. The prepared objective and input
header are below the first write and are never overwritten. -/
def Outside (s t : State b) (P : Layout) (n : ℕ) : Prop :=
  ∀ z : Word b, (z.val < P.wt ∨ P.wt+n ≤ z.val) →
    (z.val < P.flag ∨ P.flag+n ≤ z.val) →
    (z.val < P.key ∨ P.key+8*n ≤ z.val) → t.mem z = s.mem z

variable {start : State b} {xs : ℕ → Item}

structure Prefix (start s : State b) (P : Layout) (xs : ℕ → Item) (i j n : ℕ) : Prop where
  ready : Ready s P i j n
  done : ∀ k < j, Output s P i k (xs k)
  todo : ∀ k, j ≤ k → k < n → Input s P i k (xs k)
  frame : Outside start s P n

def update (s : State b) := execute save (compute s)

theorem one (pre : Prefix start s P xs i j n) (room : Room P b n)
    (hb : 1 < b) (hi : i < b) (hj : j < n) :
    Exec body s 44 (update s) ∧ Prefix start (update s) P xs i (j+1) n := by
  have h := pre.todo j le_rfl hj
  obtain ⟨a,hp,hv⟩ := compute_correct h pre.ready hb hi
  have hf : Frame s (update s) P j := save_frame a room hj
  refine ⟨Exec.seq (block_exec fetch s)
    (Exec.seq (Exec.seq (block_exec Step.extract _) (block_exec Signed.double _)) (block_exec save _)),
      advance a hj room.space, ?_, ?_, ?_⟩
  · intro k hk
    by_cases he : k=j
    · subst k; exact store_pair a room hj hp hv h.fitW h.fitL h.fitR
    exact (pre.done k (by omega)).keep hf room hj (by omega) he
  · intro k hl hk
    exact (pre.todo k (by omega) hk).keep hf room hj hk (by omega)
  · intro z hw hflag hkey
    exact (hf z (by omega) (by omega) (by omega)).trans (pre.frame z hw hflag hkey)

theorem scan (pre : Prefix start s P xs i j n) (room : Room P b n)
    (hb : 1 < b) (hi : i < b) {k : ℕ} (hk : j+k=n) :
    ∃ t, Exec (.loop 171 body) s (46*k+1) t ∧ Prefix start t P xs i n n := by
  induction k generalizing s j with
  | zero =>
    have he : j=n := by omega
    subst j
    have hc : s.reg 171 = word b 0 := by rw [pre.ready.remaining,Nat.sub_self]
    exact ⟨s,Exec.stop hc, pre⟩
  | succ k ih =>
    have hf := room.space
    have hn : s.reg 171 ≠ word b 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [pre.ready.remaining,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨he,post⟩ := one pre room hb hi (by omega)
    obtain ⟨t,ht,done⟩ := ih post (by omega)
    rw [show 46*(k+1)+1 = 1+44+1+(46*k+1) by omega]
    exact ⟨t, Exec.more hn he ht, done⟩

/-- List exactly in the order consumed by the static adjustment pass. -/
def endpoints (xs : ℕ → Item) (j : ℕ) : ℕ → List Adjust.Entry
  | 0 => []
  | n+1 => ⟨(xs j).left,0⟩ :: ⟨(xs j).right,0⟩ :: endpoints xs (j+1) n

theorem endpoints_length (xs : ℕ → Item) (j n : ℕ) :
    (endpoints xs j n).length = 2*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [endpoints, ih, Nat.mul_add]

theorem tape (h : ∀ k < n, Output s P i k (xs k)) {m : ℕ} (hm : j+m=n) :
    Adjust.Tape s (P.key+8*j) (endpoints xs j m) := by
  induction m generalizing j with
  | zero => trivial
  | succ m ih =>
    rw [endpoints]
    have ho := h j (by omega)
    refine ⟨ho.left, ho.right, ?_⟩
    rw [show P.key+8*j+4+4 = P.key+8*(j+1) by omega]
    exact ih (by omega)

/-- The actual compiled pass, including all pointer updates, jumps and
halt. Input assumptions concern the loaded values, their semantic
pair invariants, and signed no-overflow ranges, not the output. -/
theorem compiled (room : Room P b n) (hb : 1 < b) (hi : i < b)
    (h : ∀ j < n, Input s P i j (xs j)) (hcount : s.reg 171 = word b n)
    (hw : s.reg 172 = word b P.wt) (hf : s.reg 173 = word b P.flag)
    (hk : s.reg 174 = word b P.key) (ho : s.reg 209 = word b P.obj)
    (hbit : (s.reg 210).val = i) (text : code.span < 2^b) :
    ∃ t, run (compile code) (46*n+5) (word b 0) s = some t ∧
      (∀ j < n, Output t P i j (xs j)) ∧
      Adjust.Tape t P.key (endpoints xs 0 n) ∧ Outside s t P n := by
  have pre : Prefix s (execute setup s) P xs i 0 n := by
    refine ⟨⟨hcount,hw,hf,hk,ho,hbit,rfl,rfl,rfl⟩, ?_, ?_, fun _ _ _ _ => rfl⟩
    · intro j hj; omega
    · intro j _ hj
      have z := h j hj
      exact ⟨z.objective,z.weight,z.matched,z.lp,z.rp,z.valid,z.fitW,z.fitL,z.fitR⟩
  obtain ⟨t,ht,v⟩ := scan pre room hb hi (Nat.zero_add n)
  have he : Exec code s (3+(46*n+1)) t := Exec.seq (block_exec setup s) ht
  rw [show 46*n+5 = (3+(46*n+1))+1 by omega]
  exact ⟨t, he.run_compile text, v.done, tape v.done (Nat.zero_add n), v.frame⟩

end WMI.Cost.Double

