import WMI.SearchAtomRoot

/-!
# Actual bounded prefix before scheduling any crossing operands

This loop reads one tag at a time. Both the number of packets and the
number of ordered row queries are its outputs. When the stop is caused
by cap overflow, not a success, the final entry remains as a private
witness but the acceptance bit becomes zero.
-/
namespace WMI.Search.Trim
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b p n c d k : ℕ} {s t u : State b} {x : Packet} {xs : List Packet} {caps : Budget}


def paid (c : Budget) : Cost → Bool
  | .charge i => !(c i == 0)
  | _ => true

def accepted (c : Budget) : List Packet → Bool
  | [] => true
  | x::xs =>
    if stop c x.cost then paid c x.cost else accepted (debit c x.cost) xs

def delta : Packet → ℕ
  | .row _ => 1
  | _ => 0

theorem rows_cons (x : Packet) (xs : List Packet) :
    (Mask.queries (x::xs)).length = (Mask.queries xs).length + delta x := by
  cases x <;> rfl

theorem decode (x : Packet) :
    (request x).1 ≤ 20 ∧
    ((request x).1 = 3 ↔ x.cost = .charge false) ∧
    ((request x).1 = 4 ↔ x.cost = .charge true) ∧
    ((request x).1 = 11 ↔ x.cost = .win) ∧
    (if (request x).1 = 20 then 1 else 0 : ℕ) = delta x := by
  rcases x with e | v | v
  · rcases e with _|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|(⟨_|_,_⟩|⟨_|_,_⟩) <;>
      simp [request,tag,Parser.kind,Packet.cost,cost,delta]
  · rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;>
      simp [request,tag,Emit.knd,Packet.cost,delta]
  · simp [request,Packet.cost,delta]

def init : List Op := [.lit 24 0,.lit 25 1,.lit 26 2,.lit 27 1,.lit 28 0]
def read : List Op :=
  [.load 29 20,.alu .add 20 20 26,.alu .sub 21 21 25,.alu .add 24 24 25,
   .lit 30 3,.alu .eq 30 29 30,.lit 31 4,.alu .eq 31 29 31,
   .lit 32 11,.alu .eq 32 29 32,.lit 33 20,.alu .eq 33 29 33,.alu .add 28 28 33]

def reject := block [.lit 21 0,.lit 27 0]
def take (i : Reg) := Cmd.branch i (.op (.alu .sub i i 25)) reject
def pass := Cmd.branch 30 (take 22) (.branch 31 (take 23) (.branch 32 (.op (.lit 21 0)) .skip))
def step := Cmd.seq (block read) pass
def loop := Cmd.loop 21 step
def code := Cmd.seq (block init) loop

structure Ports (s : State b) (p n c d : ℕ) (caps : Budget) : Prop where
  ptr : s.reg 20 = word b p
  left : s.reg 21 = word b n
  cap₀ : s.reg 22 = word b (caps false)
  cap₁ : s.reg 23 = word b (caps true)
  count : s.reg 24 = word b c
  one : s.reg 25 = word b 1
  two : s.reg 26 = word b 2
  ok : s.reg 27 = word b 1
  rows : s.reg 28 = word b d
  width : 20 < 2^b
  bound : ∀ i, caps i < 2^b

structure Ready (s : State b) (p c d : ℕ) (caps : Budget) (xs : List Packet) : Prop extends
    Ports s p xs.length c d caps where
  tape : Lanes.Written s p (words request xs)
  room : p+2*xs.length < 2^b

structure Flags (s : State b) (x : Packet) : Prop where
  left : s.reg 30 = word b (if x.cost = .charge false then 1 else 0)
  right : s.reg 31 = word b (if x.cost = .charge true then 1 else 0)
  win : s.reg 32 = word b (if x.cost = .win then 1 else 0)

theorem inspect (h : Ready s p c d caps (x::xs)) :
    let t := execute read s
    Ready t (p+2) (c+1) (d+delta x) caps xs ∧ Flags t x := by
  intro t
  have width := h.width
  have hi := h.room
  rw [List.length_cons] at hi
  obtain ⟨le,a,v,w,f⟩ := decode x
  have tag' : s.mem (s.reg 20) = word b (request x).1 := by rw [h.ptr];exact h.tape.1
  have eq (i : ℕ) (hi : i ≤ 20) :
      Bin.eval .eq (s.mem (s.reg 20)) (word b i) =
        word b (if (request x).1 = i then 1 else 0) := by
    rw [tag',Bin.eval,word_exact (by omega),word_exact (by omega)]
  refine ⟨⟨⟨?_,?_,h.cap₀,h.cap₁,?_,h.one,h.two,h.ok,?_,width,h.bound⟩,
    written_same (s:=s) rfl h.tape.2.2,by omega⟩,?_,?_,?_⟩
  · change Bin.eval .add (s.reg 20) (s.reg 26) = _
    rw [h.ptr,h.two,Parser.add]
  · change Bin.eval .sub (s.reg 21) (s.reg 25) = _
    rw [h.left,h.one,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  · change Bin.eval .add (s.reg 24) (s.reg 25) = _
    rw [h.count,h.one,Parser.add]
  · change Bin.eval .add (s.reg 28) (Bin.eval .eq (s.mem (s.reg 20)) (word b 20)) = _
    rw [h.rows,eq 20 le_rfl,f,Parser.add]
  · change Bin.eval .eq (s.mem (s.reg 20)) (word b 3) = _
    rw [eq 3 (by decide)]; simp only [a]
  · change Bin.eval .eq (s.mem (s.reg 20)) (word b 4) = _
    rw [eq 4 (by decide)]; simp only [v]
  · change Bin.eval .eq (s.mem (s.reg 20)) (word b 11) = _
    rw [eq 11 (by decide)]; simp only [w]

def Output (t : State b) (c d : ℕ) (a : Bool) :=
  t.reg 24=word b c ∧ t.reg 28=word b d ∧ t.reg 27=word b a.toNat

def Result (t : State b) (p c d : ℕ) (caps : Budget) (xs : List Packet) (x : Packet) :=
  if stop caps x.cost then t.reg 21 = word b 0 ∧ Output t c d (paid caps x.cost)
  else Ready t p c d (debit caps x.cost) xs

theorem decide_step (h : Ready s p c d caps xs) (fl : Flags s x) :
    ∃ t k, Exec pass s k t ∧ k ≤ 6 ∧ t.mem=s.mem ∧ Result t p c d caps xs x := by
  have nz := Emit.nz (b:=b) (i:=1) (by decide) (by have := h.width;omega)
  obtain ⟨a,v,w⟩ := fl
  unfold Result
  cases hx : x.cost with
  | idle =>
    simp only [hx,reduceCtorEq,ite_false] at a v w
    exact ⟨_,_,.no a (.no v (.no w .skip)),by decide,rfl,h⟩
  | win =>
    simp only [hx,reduceCtorEq,ite_false,ite_true] at a v w
    exact ⟨_,_,.no a (.no v (.yes (w ▸ nz) .op)),by decide,rfl,rfl,h.count,h.rows,h.ok⟩
  | charge i =>
    have hi := h.bound i
    by_cases zero : caps i=0
    · have stop' : stop caps (.charge i)=true := by simp [stop,zero]
      have paid' : paid caps (.charge i)=false := by simp [paid,zero]
      simp only [stop',ite_true,paid']
      cases i
      · simp only [hx,ite_true] at a
        have empty : s.reg 22=word b 0 := by rw [h.cap₀,zero]
        exact ⟨_,_,.yes (a ▸ nz) (.no empty (block_exec _ _)),by decide,rfl,rfl,h.count,h.rows,rfl⟩
      · simp [hx] at a v
        have empty : s.reg 23=word b 0 := by rw [h.cap₁,zero]
        exact ⟨_,_,.no a (.yes (v ▸ nz) (.no empty (block_exec _ _))),by decide,rfl,rfl,h.count,h.rows,rfl⟩
    · have stop' : stop caps (.charge i)=false := by simp [stop,zero]
      have pos := Emit.nz (Nat.pos_of_ne_zero zero) hi
      have bound : ∀ j, debit caps (.charge i) j < 2^b := by
        intro j
        have := h.bound j
        simp only [debit]
        split <;> omega
      simp only [stop', Bool.false_eq_true,ite_false]
      cases i
      · simp only [hx,ite_true] at a
        refine ⟨_,_,.yes (a ▸ nz) (.yes (h.cap₀ ▸ pos) .op),by decide,rfl,
          ⟨h.ptr,h.left,?_,h.cap₁,h.count,h.one,h.two,h.ok,h.rows,h.width,bound⟩,
          written_same (s:=s) rfl h.tape,h.room⟩
        change Bin.eval .sub (s.reg 22) (s.reg 25) = word b (caps false-1)
        rw [h.cap₀,h.one,Parser.sub (by omega) hi]
      · simp [hx] at a v
        refine ⟨_,_,.no a (.yes (v ▸ nz) (.yes (h.cap₁ ▸ pos) .op)),by decide,rfl,
          ⟨h.ptr,h.left,h.cap₀,?_,h.count,h.one,h.two,h.ok,h.rows,h.width,bound⟩,
          written_same (s:=s) rfl h.tape,h.room⟩
        change Bin.eval .sub (s.reg 23) (s.reg 25) = word b (caps true-1)
        rw [h.cap₁,h.one,Parser.sub (by omega) hi]

end WMI.Search.Trim
