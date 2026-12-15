import WMI.GXCompactPacket

/-! # A packet step in the variable-width repacker -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Compact
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

structure Ready (s : State b) (x d q L k m : ℕ) : Prop where
  src : s.reg 10=word b x
  dst : s.reg 11=word b d
  qval : s.reg 12=word b q
  size : s.reg 13=word b L
  width : s.reg 14=word b b
  one : s.reg 15=word b 1
  left : s.reg 16=word b m
  pos : s.reg 17=word b k

def pre : List Op :=
  [.alu .shl 18 15 17,.alu .sub 18 18 15,.alu .sub 19 14 17,.mov 20 10,.mov 21 11,
   .alu .add 22 11 12,.mov 23 12]
def advance : List Op :=
  [.alu .add 10 10 12,.alu .sub 16 16 15,.alu .add 17 17 13,.alu .lt 27 17 14]
def again : List Op := [.alu .add 11 11 12,.alu .sub 17 17 14]

def step := Cmd.seq (block pre)
  (.seq packets (.seq (block advance) (.branch 27 (.op (.mov 11 11)) (block again))))

theorem launch (A : Ready s x d q L k m) (hk : k < b) :
    Plane (execute pre s) x d (d+q) q k ∧ Ready (execute pre s) x d q L k m := by
  refine ⟨⟨A.src,A.dst,?_,A.qval,?_,?_,A.pos,A.one⟩,
    ⟨A.src,A.dst,A.qval,A.size,A.width,A.one,A.left,A.pos⟩⟩
  · change Bin.eval .add (s.reg 11) (s.reg 12)=_
    rw [A.dst,A.qval,wAdd]
  · change Bin.eval .sub (Bin.eval .shl (s.reg 15) (s.reg 17)) (s.reg 15)=_
    rw [A.one,A.pos,Slice.makeLow (by omega) hk.le]
  · change Bin.eval .sub (s.reg 14) (s.reg 17)=_
    rw [A.width,A.pos,wSub Nat.lt_two_pow_self hk.le]

theorem Ready.rest (A : Ready s x d q L k m) (e : Exec packets s a t) :
    Ready t x d q L k m := by
  constructor
  all_goals rw [Rows.saved e _ (by decide)]
  all_goals first | exact A.src | exact A.dst | exact A.qval | exact A.size | exact A.width |
                  exact A.one | exact A.left | exact A.pos

theorem carry (A : Ready s x d q L k (m+1)) (hb : 2*b≤2^b)
    (hk : k<b) (hL : L≤b) (hm : m+1<2^b) :
    ∃ t, Exec (.seq (block advance) (.branch 27 (.op (.mov 11 11)) (block again))) s 7 t ∧
      t.mem=s.mem ∧ Ready t (x+q) (d+(k+L)/b*q) q L ((k+L)%b) m := by
  let v := execute advance s
  have R : Ready v (x+q) d q L (k+L) m := by
    refine ⟨?_,A.dst,A.qval,A.size,A.width,A.one,?_,?_⟩
    · change Bin.eval .add (s.reg 10) (s.reg 12)=_
      rw [A.src,A.qval,wAdd]
    · change Bin.eval .sub (s.reg 16) (s.reg 15)=_
      rw [A.left,A.one,wSub hm (by omega)];rfl
    · change Bin.eval .add (s.reg 17) (s.reg 13)=_
      rw [A.pos,A.size,wAdd]
  have test : v.reg 27 = word b (if k+L<b then 1 else 0) := by
    change Bin.eval .lt (v.reg 17) (s.reg 14)=_
    rw [R.pos,A.width,Bin.eval,word_exact (by omega),word_exact Nat.lt_two_pow_self]
  by_cases small : k+L<b
  · rw [ite_eq_left small] at test
    rw [Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,Nat.zero_mul,Nat.add_zero]
    exact ⟨_,.seq (block_exec advance s) (.yes (test ▸ wNonzero (by omega) (by decide)) .op),
      rfl,⟨R.src,R.dst,R.qval,R.size,R.width,R.one,R.left,R.pos⟩⟩
  · rw [ite_eq_right small] at test
    rw [Nat.div_eq_sub_div (by omega : 0<b) (by omega : b≤k+L),
        Nat.div_eq_of_lt (by omega : k+L-b<b),Nat.zero_add,Nat.one_mul,
        Nat.mod_eq_sub_mod (by omega : b≤k+L),Nat.mod_eq_of_lt (by omega : k+L-b<b)]
    refine ⟨_,.seq (block_exec advance s) (.no test (block_exec again v)),
      rfl,⟨R.src,?_,R.qval,R.size,R.width,R.one,R.left,?_⟩⟩
    · change Bin.eval .add (v.reg 11) (v.reg 12)=_
      rw [R.dst,R.qval,wAdd]
    · change Bin.eval .sub (v.reg 17) (v.reg 14)=_
      rw [R.pos,R.width,wSub (by omega) (by omega)]

theorem step_exec (A : Ready s x d q L k (m+1))
    (fit : x+q≤2^b) (room : d+q+q≤x) (hb : 2*b≤2^b)
    (hk : k<b) (hL : L≤b) (hm : m+1<2^b) :
    ∃ t, Exec step s (7+((1+14*q)+7)) t ∧ Ready t (x+q) (d+(k+L)/b*q) q L ((k+L)%b) m ∧
      Gather.Outside s t d (q+q) ∧ Pair s t x d (d+q) q k := by
  obtain ⟨A₀,R⟩ := launch A hk
  obtain ⟨v,run,fr,data⟩ := packet A₀ fit le_rfl room (by omega)
  obtain ⟨t,go,mem,R'⟩ := carry (R.rest run) hb hk hL hm
  refine ⟨_,.seq (block_exec pre _) (.seq run go),R',?_,?_⟩
  · intro z h
    rw [mem]
    exact fr _ (by omega) (by omega)
  · intro i hi
    rw [mem]
    exact data i hi

end WMI.GX.Net.Physical.Book.Link.Build.Compact
