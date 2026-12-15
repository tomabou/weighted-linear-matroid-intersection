import WMI.SearchFilterPrices

/-! # A uniform packed equality and availability filter -/
namespace WMI.Search.Cross.Filter
open WMI.RAM WMI.GX.Bits WMI.GX.Net.Lane

variable {b n p a k q d u w c da r : ℕ} {s t y : State b} {x : Word b}

def setup : List Op := [.lit 64 1,.mov 65 0,.alu .mul 66 6 7]
def begin : List Op :=
  [.load 67 60,.load 68 62,.alu .band 67 67 68,.alu .bxor 67 67 68,
    .alu .add 62 62 64,.mov 69 63]
def lane : List Op :=
  [.load 70 62,.alu .add 62 62 64,.load 71 62,.alu .add 62 62 64,.alu .bxor 70 70 71,
    .alu .band 70 70 67,.alu .bxor 67 70 67,.alu .sub 69 69 64]
def finish : List Op :=
  [.store 65 67,.alu .add 65 65 64,.alu .add 60 60 61,.alu .sub 66 66 64]
def test : Cmd := .loop 69 (block lane)
def body : Cmd := .seq (block begin) (.seq test (block finish))
def batch : Cmd := .loop 66 body
def filter : Cmd := .seq (block setup) batch
def command : Cmd := .seq filter Cross.code

def Stable (s t : State b) :=
  ∀ j : Reg, j ≠ 62 → j.val ≤ 66 → t.reg j=s.reg j

theorem step {clocks : ℕ} (h : Exec test s clocks t) : Stable s t := by
  intro j ne le
  have other (i : Reg) (hi : 66 < i.val) : j ≠ i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value h
  simp only [test,lane,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne | exact other _ (by decide)

theorem fold_frame (h : t.mem=s.mem) : fold t c w x = fold s c w x := by
  induction w generalizing c x with
  | zero => rfl
  | succ w ih => rw [fold,ih,fold,both,both,h]

theorem run_test (addr : s.reg 62 = word b c) (one : s.reg 64 = word b 1)
    (todo : s.reg 69 = word b w) (fit : w < 2^b) :
    ∃ t, Exec test s (10*w+1) t ∧ t.mem=s.mem ∧ t.reg 62 = word b (c+2*w) ∧
      t.reg 67 = fold s c w (s.reg 67) := by
  induction w generalizing s c with
  | zero => exact ⟨s,.stop todo,rfl,addr,rfl⟩
  | succ w ih =>
    let y := execute lane s
    have flag : s.reg 69 ≠ word b 0 := by rw [todo]; exact Emit.nz (by omega) fit
    have inc : Bin.eval .add (s.reg 62) (s.reg 64) = word b (c+1) := by
      rw [addr,one,Parser.add]
    have addr' : y.reg 62 = word b (c+2) := by
      change Bin.eval .add (Bin.eval .add (s.reg 62) (s.reg 64)) (s.reg 64) = _
      rw [inc,one,Parser.add]
    have todo' : y.reg 69 = word b w := by
      change Bin.eval .sub (s.reg 69) (s.reg 64) = _
      rw [todo,one,Parser.sub (by omega) fit,Nat.add_sub_cancel]
    have ans : y.reg 67 = both s c (s.reg 67) := by
      change Support.live (Bin.eval .bxor (s.mem (s.reg 62)) (s.mem
        (Bin.eval .add (s.reg 62) (s.reg 64)))) (s.reg 67) = _
      rw [inc,addr];rfl
    obtain ⟨t,run,fr,p,out⟩ := ih addr' one todo' (by omega)
    refine ⟨t,?_,fr,?_,?_⟩
    · rw [show 10*(w+1)+1 = 1+lane.length+1+(10*w+1) by simp [lane];omega]
      exact .more flag (block_exec _ _) run
    · rw [p];congr 1;omega
    · rw [out,fold_frame (s:=s) (t:=y) rfl,ans,fold]

structure Ready (s : State b) (a c p da w q : ℕ) : Prop where
  zero : s.reg 60 = word b a
  stride : s.reg 61 = word b da
  avail : s.reg 62 = word b c
  width : s.reg 63 = word b w
  one : s.reg 64 = word b 1
  dest : s.reg 65 = word b p
  count : s.reg 66 = word b q

theorem packet_step (h : Ready s a c p da w (q+1)) (fw : w < 2^b) (fq : q+1 < 2^b) :
    ∃ t, Exec body s (10*w+11) t ∧
      Ready t (a+da) (c+(1+2*w)) (p+1) da w q ∧
      t.mem = (s.write (word b p) (packet s a c w)).mem := by
  let y := execute begin s
  have addr : y.reg 62 = word b (c+1) := by
    change Bin.eval .add (s.reg 62) (s.reg 64) = _
    rw [h.avail,h.one,Parser.add]
  have init : y.reg 67 = Support.live (s.mem (word b a)) (s.mem (word b c)) := by
    change Support.live (s.mem (s.reg 60)) (s.mem (s.reg 62)) = _
    rw [h.zero,h.avail]
  obtain ⟨u,run,mem,addr',ans⟩ := run_test addr h.one h.width fw
  have hold := step run
  have z : u.reg 60 = word b a := (hold _ (by decide) (by decide)).trans h.zero
  have st : u.reg 61 = word b da := (hold _ (by decide) (by decide)).trans h.stride
  have inc : u.reg 64 = word b 1 := (hold _ (by decide) (by decide)).trans h.one
  have endp : u.reg 65 = word b p := (hold _ (by decide) (by decide)).trans h.dest
  have ct : u.reg 66 = word b (q+1) := (hold _ (by decide) (by decide)).trans h.count
  let t := execute finish u
  refine ⟨t,?_,⟨?_,st,?_,(hold _ (by decide) (by decide)).trans h.width,inc,?_,?_⟩,?_⟩
  · rw [show 10*w+11 = begin.length+(10*w+1+finish.length) by simp [begin,finish];omega]
    exact .seq (block_exec _ _) (.seq run (block_exec _ _))
  · change Bin.eval .add (u.reg 60) (u.reg 61) = _
    rw [z,st,Parser.add]
  · rw [←Nat.add_assoc];exact addr'
  · change Bin.eval .add (u.reg 65) (u.reg 64) = _
    rw [endp,inc,Parser.add]
  · change Bin.eval .sub (u.reg 66) (u.reg 64) = _
    rw [ct,inc,Parser.sub (by omega) fq,Nat.add_sub_cancel]
  · change (u.write (u.reg 65) (u.reg 67)).mem = _
    rw [endp,ans,init,fold_frame (s:=s) (t:=y) rfl]
    change u.mem=s.mem at mem
    unfold State.write
    simp only [mem];rfl

end WMI.Search.Cross.Filter
