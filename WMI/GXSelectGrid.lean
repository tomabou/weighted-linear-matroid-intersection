import WMI.GXCompactField

/-! # Logical free-slot rows read through the live inverse permutation -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Select
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w f p : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

def init : List Op :=
  [.load 47 40,.alu .add 47 47 41,.load 47 47,.alu .mul 47 47 43,.alu .add 187 42 47,
   .mov 188 44,.mov 189 43,.lit 186 1]
def bump : List Op :=
  [.alu .add 40 40 46,.alu .add 44 44 43,.alu .sub 45 45 46]
def row := Cmd.seq (block init) (.seq Gather.line (block bump))
def grid := Cmd.loop 45 row
def ticks (n w : ℕ) := 1+n*(14+7*w)

structure Args (s : State b) (f p x w d n : ℕ) : Prop where
  fwd : s.reg 40=word b f
  pos : s.reg 41=word b p
  start : s.reg 42=word b x
  stride : s.reg 43=word b w
  dest : s.reg 44=word b d
  count : s.reg 45=word b n
  one : s.reg 46=word b 1

structure Room (b f p x w d n m : ℕ) : Prop where
  fwd : f+n ≤ d
  pos : p+m ≤ d
  start : x+m*w ≤ d
  dest : d+n*w ≤ 2^b
  left : n<2^b
  stride : w<2^b

def Input (s : State b) (f p n m : ℕ) (ids : Fin n → Fin m) :=
  ∀ i : Fin n, ∃ l : Fin m, s.mem (word b (f+i.val))=word b l.val ∧
     s.mem (word b (p+l.val))=word b (ids i).val

theorem Args.ready (A : Args s f p x w d n) (label : s.mem (word b f)=word b j)
    (image : s.mem (word b (p+j))=word b i) :
    Gather.Cursor (execute init s) (x+i*w) d w := by
  refine ⟨?_,A.dest,rfl,A.stride⟩
  change Bin.eval .add (s.reg 42) (Bin.eval .mul
    (s.mem (Bin.eval .add (s.mem (s.reg 40)) (s.reg 41))) (s.reg 43))=_
  rw [A.start,A.fwd,A.pos,A.stride,label,wAdd,Nat.add_comm j,image,wMul,wAdd]

theorem Args.next (A : Args s f p x w d (n+1)) (fit : n+1<2^b)
    (ex : Exec Gather.line (execute init s) k t) :
    Args (execute bump t) (f+1) p x w (d+w) n := by
  have prev : Args t f p x w d (n+1) := by
    constructor
    all_goals rw [Rows.saved ex _ (by decide)]
    all_goals first | exact A.fwd | exact A.pos | exact A.start | exact A.stride |
                    exact A.dest | exact A.count | exact A.one
  refine ⟨?_,prev.pos,prev.start,prev.stride,?_,?_,prev.one⟩
  · change Bin.eval .add (t.reg 40) (t.reg 46)=_
    rw [prev.fwd,prev.one,wAdd]
  · change Bin.eval .add (t.reg 44) (t.reg 43)=_
    rw [prev.dest,prev.stride,wAdd]
  · change Bin.eval .sub (t.reg 45) (t.reg 46)=_
    rw [prev.count,prev.one,wSub fit (by omega)];rfl

theorem grid_exec (ids : Fin n → Fin m) (A : Args s f p x w d n)
    (R : Room b f p x w d n m) (I : Input s f p n m ids) :
    ∃ t, Exec grid s (ticks n w) t ∧ Gather.Outside s t d (n*w) ∧
      ∀ i : Fin n, ∀ j<w, t.mem (word b (d+i.val*w+j))=s.mem (word b (x+(ids i).val*w+j)) := by
  induction n generalizing s d f with
  | zero =>
    rw [ticks,Nat.zero_mul]
    exact ⟨_,.stop A.count,fun _ _ => rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have pf := R.fwd
    have pp := R.pos
    have mx := R.start
    have hd := R.dest
    have count := R.left
    rw [Nat.succ_mul] at hd
    have bound (i : Fin (n+1)) : x+(ids i).val*w+w ≤ d := by
      have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (ids i).isLt)
      rw [Nat.succ_mul] at this;omega
    obtain ⟨l,label,image⟩ := I 0
    obtain ⟨u,ex,copy,fr⟩ := Gather.line_exec (A.ready label image)
      ((bound 0).trans (by omega)) (by omega) R.stride (.inl (bound 0))
    have more : Input (execute bump u) (f+1) p n m (fun i => ids i.succ) := by
      intro i
      obtain ⟨z,h₁,h₂⟩ := I i.succ
      have zi := z.isLt
      refine ⟨z,?_,?_⟩
      · change u.mem _ = _
        rw [fr _ (.inl (by rw [word_exact (by omega)];omega)),show f+1+i.val=f+i.succ.val by
            rw [Fin.val_succ];omega]
        exact h₁
      · change u.mem _ = _
        rw [fr _ (.inl (by rw [word_exact (by omega)];omega))]
        exact h₂
    obtain ⟨t,go,other,out⟩ := ih _ (A.next count ex)
      ⟨by omega,by omega,by omega,by omega,by omega,R.stride⟩ more
    refine ⟨t,?_,?_,?_⟩
    · rw [show ticks (n+1) w = 1+(init.length+((1+7*w)+bump.length))+1+ticks n w by
        unfold ticks;rw [Nat.succ_mul];simp [init,bump];omega]
      exact .more (A.count ▸ wNonzero count (by omega))
        (.seq (block_exec _ _) (.seq ex (block_exec _ _))) go
    · intro z hz
      rw [Nat.succ_mul] at hz
      exact (other _ (by omega)).trans (fr _ (by omega))
    · intro i j hj
      cases i using Fin.cases with
      | zero =>
        rw [Fin.val_zero,Nat.zero_mul,Nat.add_zero,other _ (.inl (by rw [word_exact (by omega)];omega))]
        exact copy j hj
      | succ i =>
        rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm (i.val*w),←Nat.add_assoc,out i j hj]
        have lt := bound i.succ
        exact fr _ (.inl (by rw [word_exact (by omega)];omega))

end WMI.GX.Net.Physical.Book.Link.Build.Select
