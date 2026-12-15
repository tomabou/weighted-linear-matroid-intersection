import WMI.GXCompactLine

/-! # Rows of a densely packed field matrix without lane unpacking -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Compact
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

def init : List Op := [.mov 10 30,.mov 11 31,.mov 12 32,.mov 13 33,.mov 14 34,
  .lit 15 1,.mov 16 35,.lit 17 0]
def bump : List Op := [.alu .add 30 30 36,.alu .add 31 31 37,.lit 39 1,.alu .sub 38 38 39]
def row : Cmd := .seq (block init) (.seq line (block bump))
def grid := Cmd.loop 38 row
def ticks (r n q L : ℕ) := 1+r*(14+lineTicks q (Rows.parts n L))

structure Args (s : State b) (x d q L r n : ℕ) : Prop where
  src : s.reg 30=word b x
  dst : s.reg 31=word b d
  width : s.reg 32=word b q
  lanes : s.reg 33=word b L
  bits : s.reg 34=word b b
  chunks : s.reg 35=word b (Rows.parts n L)
  xs : s.reg 36=word b (Rows.stride n q L)
  ds : s.reg 37=word b (Rows.stride n q b)
  count : s.reg 38=word b r

structure Bound (b x d q L r n : ℕ) : Prop where
  hb : 2*b ≤ 2^b
  pos : 0<L
  lanes : L≤b
  rows : r<2^b
  chunks : Rows.parts n L<2^b
  endSrc : x+r*Rows.stride n q L ≤ 2^b
  apart : d+r*Rows.stride n q b+q ≤ x

theorem Args.ready (A : Args s x d q L r n) :
    Ready (execute init s) x d q L 0 (Rows.parts n L) :=
  ⟨A.src,A.dst,A.width,A.lanes,A.bits,rfl,A.chunks,rfl⟩

theorem Args.move (A : Args s x d q L (r+1) n) (h : r+1<2^b)
    (ex : Exec line (execute init s) k t) :
    Args (execute bump t) (x+Rows.stride n q L) (d+Rows.stride n q b) q L r n := by
  have prev : Args t x d q L (r+1) n := by
    constructor
    all_goals rw [Rows.saved ex _ (by decide)]
    all_goals first | exact A.src | exact A.dst | exact A.width | exact A.lanes | exact A.bits |
                    exact A.chunks | exact A.xs | exact A.ds | exact A.count
  refine ⟨?_,?_,prev.width,prev.lanes,prev.bits,prev.chunks,prev.xs,prev.ds,?_⟩
  · change Bin.eval .add (t.reg 30) (t.reg 36)=_
    rw [prev.src,prev.xs,wAdd]
  · change Bin.eval .add (t.reg 31) (t.reg 37)=_
    rw [prev.dst,prev.ds,wAdd]
  · change Bin.eval .sub (t.reg 38) (word b 1)=_
    rw [prev.count,wSub h (by omega)];rfl

theorem low (h : 0<L) (hj : j<n) (ha : a<q) : j/L*q+a < Rows.stride n q L := by
  have hh := (Nat.div_lt_iff_lt_mul h).mpr (hj.trans_le (Rect.cover n _ h))
  have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hh)
  rw [Nat.succ_mul] at this
  unfold Rows.stride;omega

theorem grid_exec (A : Args s x d q L r n) (B : Bound b x d q L r n) :
    ∃ t, Exec grid s (ticks r n q L) t ∧ Gather.Outside s t d (r*Rows.stride n q b+q) ∧
      ∀ i<r, ∀ j<n, ∀ a<q, read t (d+i*Rows.stride n q b) q j a =
        (s.mem (word b (x+i*Rows.stride n q L+j/L*q+a))).val.testBit (j%L) := by
  induction r generalizing s x d with
  | zero =>
    rw [ticks,Nat.zero_mul]
    exact ⟨_,.stop A.count,fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ r ih =>
    have cap := B.endSrc
    have gap := B.apart
    have len := B.rows
    rw [Nat.succ_mul] at cap gap
    have R : Room b x d q L n := ⟨B.hb,B.pos,B.lanes,B.chunks,by omega,by omega⟩
    obtain ⟨v,run,fr,data⟩ := line_exec R A.ready
    have next := A.move B.rows run
    obtain ⟨t,rest,other,out⟩ := ih next ⟨B.hb,B.pos,B.lanes,by omega,B.chunks,by omega,by omega⟩
    refine ⟨t,?_,?_,?_⟩
    · rw [show ticks (r+1) n q L =
          1+(init.length+(lineTicks q (Rows.parts n L)+bump.length))+1+ticks r n q L by
            unfold ticks;rw [Nat.succ_mul];simp [init,bump];omega]
      exact .more (A.count ▸ wNonzero B.rows (by omega))
        (.seq (block_exec _ _) (.seq run (block_exec _ _))) rest
    · intro p hp
      rw [Nat.succ_mul] at hp
      exact (other _ (by omega)).trans (fr _ (by omega))
    · rintro (_|i) hi j hj a ha
      · have lt := low (B.pos.trans_le B.lanes) hj ha
        rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero,read,
          other _ (.inl (by rw [word_exact (by omega)];omega))]
        exact data _ hj _ ha
      · have got := out i (by omega) j hj a ha
        have lt := low B.pos hj ha
        have le := Nat.mul_le_mul_right (Rows.stride n q L) (Nat.succ_le_of_lt
          (show i<r by omega))
        rw [Nat.succ_mul] at le
        have addr : x+Rows.stride n q L+i*Rows.stride n q L+j/L*q+a < 2^b := by omega
        have kept := fr (word b (x+Rows.stride n q L+i*Rows.stride n q L+j/L*q+a))
          (.inr (by rw [word_exact addr];omega))
        change (execute bump v).mem _ = s.mem _ at kept
        rw [kept] at got
        rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm (i*Rows.stride n q b),
          Nat.add_comm (i*Rows.stride n q L),←Nat.add_assoc,←Nat.add_assoc]
        exact got

end WMI.GX.Net.Physical.Book.Link.Build.Compact
