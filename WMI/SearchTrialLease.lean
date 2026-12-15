import WMI.SearchTrialCaps

/-!
# Contract for a fresh trial

A lease is monotone in the cap. A reject may destroy any word in its
own lease, including marks, but no previous trial initialized new
marks in the lease of a larger cap. Restarts therefore need neither
an array clear per atom nor a rollback transaction.
-/
namespace WMI.Search.Trials
open WMI.RAM WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b r n h i f a d p q x y z j k l : ℕ} {s t u : State b}
variable {g : Frozen} {ss : List Seed} {run : Cmd} {origin : State b}

structure Job where
  r : ℕ
  n : ℕ
  top : ℕ
  header : ℕ
  base : ℕ
  queue : ℕ
  beginAt : ℕ → ℕ
  output : ℕ → ℕ
  clocks : ℕ → ℕ

variable {J : Job}

def shield (r : Reg) := r=141 ∨ r=163 ∨ r=165 ∨ r=170 ∨ r=178 ∨ r=179

structure Safe (J : Job) (b : ℕ) (ts : List Tick) : Prop where
  positive : 0 < J.r
  bound : J.n*J.r+2*J.r < 2^b
  width : 30 < 2^b
  clock : J.top < 2^b
  low : J.header+3 ≤ J.base
  head : J.base ≤ J.beginAt 1
  order : Monotone J.beginAt
  space : ∀ h, 0 < h → h ≤ J.r →
    J.beginAt h ≤ J.output h ∧
      J.output h + 2*(answer ts).length ≤ J.queue
  high : J.queue+(answer ts).length < 2^b
  left : quantity false ts ≤ J.r
  right : quantity true ts ≤ J.n

def Live (J : Job) (origin : State b) (s : State b) (h : ℕ) :=
  Zone (fun i => shield i ∧ i ≠ 170) J.base (J.beginAt h) origin s ∧ s.reg 170=word b h

theorem Live.header {ts : List Tick} (live : Live J origin s h)
    (ok : Safe J b ts) (header : Header origin J.header J.r J.n J.top) :
    Header s J.header J.r J.n J.top := by
  have low := ok.low
  have queue := ok.high
  have le := ok.head
  obtain ⟨lo,hi⟩ := ok.space 1 (by decide) ok.positive
  have fr (i : ℕ) (lt : i < J.base) : s.mem (word b i) = origin.mem (word b i) :=
    live.1.mem _ (.inl (by rw [word_exact (by omega)];exact lt))
  exact ⟨(live.1.keep _ (by decide) ⟨Or.inr (Or.inr (Or.inl rfl)),by decide⟩).trans header.ptr,
    (fr _ (by omega)).trans header.size,(fr _ (by omega)).trans header.count,
    (fr _ (by omega)).trans header.top⟩

def boundary (J : Job) (h : ℕ) := J.beginAt (min (2*h) J.r)

/-- The same `run` is entered on every trial. Its inputs are the actual
state with the new caps. Its output may be a failed attempt. -/
def Trial (run : Cmd) (J : Job) (origin : State b) (g : Frozen) (ss : List Seed) :=
  ∀ (h : ℕ), 0 < h → h ≤ J.r → ∀ s : State b, Live J origin s h →
    s.reg 90=word b (normal J.r J.n h false) →
    s.reg 91=word b (normal J.r J.n h true) →
    ∃ t k, Exec run s k t ∧ k ≤ J.clocks h ∧
      deliver t (J.output h) (epoch (normal J.r J.n h) g.dag ss [] []) ∧
      t.reg 170=s.reg 170 ∧ t.reg 163=s.reg 163 ∧
      t.reg 165=s.reg 165 ∧
      (∀ z : Word b, z.val<J.beginAt h → t.mem z=s.mem z) ∧
      (h<J.r → Zone (fun i => shield i ∧ i ≠ 170) (J.beginAt h) (boundary J h) s t)

def per (J : Job) (h : ℕ) := J.clocks h+5*(normal J.r J.n h true)+22

def spent (J : Job) : ℕ → ℕ
 | 0 => 0
 | i+1 => spent J i + per J (capAt J.r i)

def body (run : Cmd) := Cmd.seq caps (.seq run decideNext)
def repeatTrials (run : Cmd) := Cmd.loop 171 (body run)
def start : List Op := [.lit 170 1,.lit 171 1]
def code (run : Cmd) := Cmd.seq (block start) (.seq (repeatTrials run) (block restore))

def Complete (J : Job) (origin t : State b) (h : ℕ) (ts : List Tick) :=
  Parser.Input t (J.output h) J.queue (answer ts) ∧
  Header t J.header J.r J.n J.top ∧
  t.reg 170=word b h ∧
  ∀ z : Word b, z.val<J.base → t.mem z=origin.mem z

end WMI.Search.Trials
