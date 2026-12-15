import WMI.SearchSeedBridge

/-!
# Parsing a chronological accepted event tape on the flat RAM

Every event has two words: kind (including the orientation/role) and
payload (the label, or the serial for a marker). The stack is a plain
array of labels in root-to-top order. It is never necessary to consult
the discarded prefix or to reverse the stack in memory.

The validity precondition in the one-step lemma is discharged by
the chronological traversal theorem in the loop interface.
-/
namespace WMI.Search.Parser
open WMI.RAM

def label : Node → ℕ
  | .source _ g | .target _ g => g

def kind : Event → ℕ
  | .marker _ => 0
  | .reject i _ => 1+i.toNat
  | .enter i _ => 3+i.toNat
  | .expose i _ => 5+i.toNat
  | .ret (.source i _) => 7+i.toNat
  | .ret (.target i _) => 9+i.toNat
  | .success _ => 11

def payload : Event → ℕ
  | .marker g | .reject _ g | .enter _ g | .expose _ g | .success g => g
  | .ret v => label v

def applyEvent (vs : Seen) : Event → Seen
  | .enter i g => .source i g :: vs
  | .expose i g => .target i g :: vs
  | .ret _ => vs.tail
  | _ => vs

def more : Event → ℕ
  | .success _ => 0
  | _ => 1

variable {b a u k n : ℕ} {s t : State b} {e : Event} {es : List Event} {vs : Seen}

def Tape (s : State b) : ℕ → List Event → Prop
  | _,[] => True
  | a,e::es => s.mem (word b a) = word b (kind e) ∧
      s.mem (word b (a+1)) = word b (payload e) ∧ Tape s (a+2) es

def StackAt (s : State b) (u : ℕ) : Seen → Prop
  | [] => True
  | v::vs => s.mem (word b (u+vs.length)) = word b (label v) ∧ StackAt s u vs

def Frame (s t : State b) (u k : ℕ) : Prop :=
  ∀ z : Word b, z.val < u ∨ u + k ≤ z.val → t.mem z = s.mem z

structure Ready (s : State b) (a u d n : ℕ) : Prop where
  ptr : s.reg 162 = word b a
  base : s.reg 163 = word b u
  todo : s.reg 164 = word b n
  depth : s.reg 165 = word b d
  one : s.reg 166 = word b 1
  lb : s.reg 167 = word b 3
  mid : s.reg 168 = word b 7
  ub : s.reg 169 = word b 11

def init : List Op :=
  [.lit 165 0,.lit 166 1,.lit 167 3,.lit 168 7,.lit 169 11,.lit 170 1]

/-- r170=0 denotes success. A speculative write is always to the first
unused stack slot. The threshold differences select push and pop. -/
def step : List Op :=
  [.load 171 162, .alu .add 162 162 166, .load 172 162, .alu .add 162 162 166,
   .alu .add 173 163 165, .store 173 172, .alu .lt 174 171 167, .alu .lt 175 171 168,
   .alu .lt 170 171 169, .alu .sub 176 175 174, .alu .sub 177 170 175,
   .alu .add 165 165 176, .alu .sub 165 165 177, .alu .sub 164 164 166,
   .alu .mul 164 164 170]

def code : Cmd := .seq (block init) (.loop 164 (block step))

theorem add (x y : ℕ) : Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.mul_mod]

theorem sub {x y : ℕ} (h : x ≤ y) (hf : y < 2^b) :
    Bin.eval .sub (word b y) (word b x) = word b (y-x) := by
  apply Fin.ext
  rw [Bin.eval,word_exact hf,word_exact (h.trans_lt hf),word_val,
    show y+2^b-x=y-x+2^b by omega,Nat.add_mod_right,word_val]

private theorem lt {x y : ℕ} (hx : x < 2^b) (hy : y < 2^b) :
    Bin.eval .lt (word b x) (word b y) = word b (if x < y then 1 else 0) := by
  rw [Bin.eval,word_exact hx,word_exact hy]

theorem kind_le (e : Event) : kind e ≤ 11 := by
  rcases e with _|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|(⟨_|_,_⟩|⟨_|_,_⟩) <;> simp [kind]

theorem continues (e : Event) : (if kind e < 11 then 1 else 0 : ℕ) = more e := by
  rcases e with _|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|(⟨_|_,_⟩|⟨_|_,_⟩) <;> rfl

theorem effect (h : Stack.read vs (e::es) ≠ .malformed)
    (small : vs.length+1 < 2^b) (hw : 11 < 2^b) :
    Bin.eval .sub (Bin.eval .add (word b vs.length)
      (Bin.eval .sub (word b (if kind e < 7 then 1 else 0))
        (word b (if kind e < 3 then 1 else 0))))
      (Bin.eval .sub (word b (more e)) (word b (if kind e < 7 then 1 else 0))) =
      word b (applyEvent vs e).length := by
  have hret : 7 ≤ kind e → kind e < 11 → 1 ≤ vs.length := by
    cases vs with
    | cons => intros; simp
    | nil =>
      rcases e with _|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|_ <;> simp [kind,Stack.read] at h ⊢
  rw [← continues,sub (by split_ifs <;> omega) (by split_ifs <;> omega),
    sub (by split_ifs <;> omega) (by split_ifs <;> omega),add,
    sub (by split_ifs <;> omega) (by split_ifs <;> omega)]
  rcases e with _|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|(⟨_|_,_⟩|⟨_|_,_⟩) <;>
    simp [kind,applyEvent]

theorem Tape.frame (ht : Tape s a es) (fr : ∀ z : Word b, z.val < u → t.mem z=s.mem z)
    (lo : a+2*es.length ≤ u) (hi : u < 2^b) : Tape t a es := by
  induction es generalizing a with
  | nil => trivial
  | cons e es ih =>
    rw [List.length_cons] at lo
    obtain ⟨hx,hy,tail⟩ := ht
    refine ⟨?_,?_,ih tail (by omega)⟩
    · rw [fr _ (by rw [word_exact (by omega)];omega),hx]
    · rw [fr _ (by rw [word_exact (by omega)];omega),hy]

theorem StackAt.frame (h : StackAt s u vs) (high : u+vs.length < 2^b)
    (fr : ∀ z : Word b, z.val < u+vs.length → t.mem z = s.mem z) : StackAt t u vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨x,xs⟩ := h
    rw [List.length_cons] at high fr
    refine ⟨?_,ih xs (by omega) (fun z hz => fr z (by omega))⟩
    rw [fr _ (by rw [word_exact (by omega)];omega),x]

theorem advance (g : Ready s a u vs.length (es.length+1)) (hw : 11 < 2^b)
    (ht : Tape s a (e::es)) (pre : StackAt s u vs)
    (space : u+vs.length+(es.length+1) < 2^b)
    (h : Stack.read vs (e::es) ≠ .malformed) :
    let t := execute step s
    Ready t (a+2) u (applyEvent vs e).length (es.length*more e) ∧
    t.reg 170 = word b (more e) ∧ StackAt t u (applyEvent vs e) ∧
    (∀ z : Word b, z ≠ word b (u+vs.length) → t.mem z = s.mem z) := by
  intro t
  obtain ⟨hx,hy,_⟩ := ht
  have hp : t.reg 171 = word b (kind e) := by
    change s.mem (s.reg 162) = _
    rw [g.ptr,hx]
  have hq : t.reg 172 = word b (payload e) := by
    change s.mem (Bin.eval .add (s.reg 162) (s.reg 166)) = _
    rw [g.ptr,g.one,add,hy]
  have hd : t.reg 173 = word b (u+vs.length) := by
    change Bin.eval .add (s.reg 163) (s.reg 165) = _
    rw [g.base,g.depth,add]
  have mem : t.mem = (s.write (word b (u+vs.length)) (word b (payload e))).mem := by
    change (s.write (t.reg 173) (t.reg 172)).mem = _
    rw [hd,hq]
  have fr : ∀ z : Word b, z ≠ word b (u+vs.length) → t.mem z = s.mem z := by
    intro z hz
    rw [mem, State.write_ne _ _ hz]
  have carry : StackAt t u vs := pre.frame (by omega) (fun z hz => fr _ (by
    rintro rfl; rw [word_exact (by omega)] at hz;omega))
  have cont : t.reg 170 = word b (more e) := by
    change Bin.eval .lt (t.reg 171) (s.reg 169) = _
    rw [hp,g.ub,lt ((kind_le _).trans_lt hw) hw,continues]
  refine ⟨⟨?_,g.base,?_,?_,g.one,g.lb,g.mid,g.ub⟩,cont,?_,fr⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 162) (s.reg 166)) (s.reg 166) = _
    rw [g.ptr,g.one,add,add]
  · change Bin.eval .mul (Bin.eval .sub (s.reg 164) (s.reg 166)) (t.reg 170) = _
    rw [g.todo,g.one,cont,sub (by omega) (by omega),Nat.add_sub_cancel,mul]
  · have hl : t.reg 174 = word b (if kind e < 3 then 1 else 0) := by
      change Bin.eval .lt (t.reg 171) (s.reg 167) = _
      rw [hp,g.lb,lt ((kind_le _).trans_lt hw) (by omega)]
    have hm : t.reg 175 = word b (if kind e < 7 then 1 else 0) := by
      change Bin.eval .lt (t.reg 171) (s.reg 168) = _
      rw [hp,g.mid,lt ((kind_le _).trans_lt hw) (by omega)]
    change Bin.eval .sub (Bin.eval .add (s.reg 165) (Bin.eval .sub (t.reg 175) (t.reg 174)))
      (Bin.eval .sub (t.reg 170) (t.reg 175)) = _
    rw [g.depth,cont,hl,hm,effect h (by omega) hw]
  · have hit : t.mem (word b (u+vs.length)) = word b (payload e) := by rw [mem,State.write_eq]
    cases e with
    | enter | expose => exact ⟨hit,carry⟩
    | ret =>
      cases vs with
      | nil => trivial
      | cons => exact carry.2
    | _ => exact carry

end WMI.Search.Parser

