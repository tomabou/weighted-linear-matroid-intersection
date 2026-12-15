import WMI.GXEditRead

/-!
# A conditional unit decrement and exact timestamp

The same 13 operations apply to either orientation: the second
price is stored negated, so increasing its mathematical value by 1
is also a modular decrement of the physical word.
-/
namespace WMI.GX.Net.Physical.Book.Link.Edit
open WMI.RAM WMI.Search WMI.Search.Parser
open Rank (addWord timesWord nonzero)

variable {b a p n k top i : ℕ} {s t : State b} {e : Event}

def write : List Op := [.alu .sub 58 55 51,.alu .band 58 58 48,.alu .mul 59 56 49,
  .alu .add 59 59 58,.alu .mul 59 50 59,.alu .add 59 230 59,.load 60 59,
  .alu .sub 60 60 48,.store 59 60,.alu .add 60 59 48,.store 60 226,
  .alu .add 60 59 53,.store 60 48]

def finish : List Op := [.alu .add 226 226 48,.alu .sub 47 47 48]
def body := Cmd.seq (block read) (.seq (.branch 57 (block write) .skip) (block finish))
def code := Cmd.seq (block init) (.loop 47 body)

def changeMem (s : State b) (a top : ℕ) : Option ℕ → Word b → Word b
  | none => s.mem
  | some i =>
    let l := a+4*i
    let w := Bin.eval .sub (s.mem (word b l)) (word b 1)
    (((s.write (word b l) w).write (word b (l+1)) (word b top)).write
      (word b (l+3)) (word b 1)).mem

theorem dest_addr (h : Ready s a p n k top) (w : Input s p e) (wide : 11 < 2^b)
    (hi : dest n e = some i) :
    (execute write (execute read s)).reg 59 = word b (a+4*i) := by
  let u := execute read s
  have x := loaded h w
  have hk : Parser.kind e < 2^b := by have := smallCode e;omega
  obtain ⟨id',_,hl⟩ := dest_ok hi
  have sub : Bin.eval .sub (u.reg 55) (u.reg 51) = word b (Parser.kind e-7) := by
    change Bin.eval .sub ((execute read s).reg 55) (s.reg 51) = _
    rw [x.1,h.seven,Bin.eval,word_exact hk,word_exact (by omega : 7 < 2^b)]
    apply Fin.ext
    rw [word_val,word_val,show Parser.kind e+2^b-7=Parser.kind e-7+2^b by omega,Nat.add_mod_right]
  change Bin.eval .add (u.reg 230) (Bin.eval .mul (u.reg 50) (Bin.eval .add
    (Bin.eval .mul (u.reg 56) (u.reg 49)) (Bin.eval .band
      (Bin.eval .sub (u.reg 55) (u.reg 51)) (u.reg 48)))) = _
  have band : Bin.eval .band (word b (Parser.kind e-7)) (u.reg 48) =
      word b ((Parser.kind e-7) &&& 1) := by
    change Bin.eval .band _ (s.reg 48) = _
    rw [h.one,Bin.eval,word_exact (by omega : Parser.kind e-7 < 2^b),word_exact (by omega)]
  have hr := moved h
  rw [sub,band]
  unfold u
  rw [hr.base,hr.four,x.2,hr.two,timesWord,addWord,timesWord,addWord,id',Nat.mul_comm
    (payload e)]

theorem write_ok (h : Ready s a p n k top) (w : Input s p e) (wide : 11 < 2^b)
    (hi : dest n e = some i) :
    let t := execute write (execute read s)
    Ready t a (p+2) n k top ∧ t.mem = changeMem s a top (dest n e) := by
  intro t
  have u := moved h
  refine ⟨⟨u.src,u.count,u.one,u.two,u.four,u.seven,u.high,u.three,u.low,
    u.total,u.clock,u.base⟩,?_⟩
  have hx : t.reg 59 = word b (a+4*i) := dest_addr h w wide hi
  change (((s.write (t.reg 59) (Bin.eval .sub (s.mem (t.reg 59)) (s.reg 48))).write
    (Bin.eval .add (t.reg 59) (s.reg 48)) (s.reg 226)).write
    (Bin.eval .add (t.reg 59) (s.reg 53)) (s.reg 48)).mem = _
  rw [hx,h.one,h.three,h.clock,addWord,addWord,hi]
  rfl

theorem next_ok (h : Ready s a p n (k+1) top) (hk : k+1 < 2^b) :
    Ready (execute finish s) a p n k (top+1) := by
  refine ⟨h.src,?_,h.one,h.two,h.four,h.seven,h.high,h.three,h.low,h.total,?_,h.base⟩
  · change Bin.eval .sub (s.reg 47) (s.reg 48) = _
    rw [h.count,h.one,Rank.dec hk]
  · change Bin.eval .add (s.reg 226) (s.reg 48) = _
    rw [h.clock,h.one,addWord]

theorem one (h : Ready s a p n (k+1) top) (w : Input s p e) (wide : 11 < 2^b)
    (hn : n < 2^b) (fit : Size b e) (hk : k+1 < 2^b) :
    ∃ clocks t, Exec body s clocks t ∧ clocks ≤ 26 ∧
      Ready t a (p+2) n k (top+1) ∧ t.mem = changeMem s a top (dest n e) := by
  have test := selected h w wide hn fit
  cases hi : dest n e with
  | none =>
    rw [hi] at test
    refine ⟨_,_,.seq (block_exec _ _) (.seq (.no test .skip) (block_exec _ _)),
      by decide,next_ok (moved h) hk,rfl⟩
  | some i =>
    obtain ⟨hw,hm⟩ := write_ok h w wide hi
    rw [hi] at test hm
    have ne : (execute read s).reg 57 ≠ word b 0 := by
      rw [test];exact nonzero (by change 1 < 2^b;omega) (by change 0 < 1;decide)
    exact ⟨_,_,.seq (block_exec _ _) (.seq (.yes ne (block_exec _ _)) (block_exec _ _)),
      by decide,next_ok hw hk,hm⟩

end WMI.GX.Net.Physical.Book.Link.Edit
