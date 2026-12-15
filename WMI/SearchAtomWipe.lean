import WMI.SearchAtomErase

/-! # Traversing the real incoming token stream, excluding passive markers -/
namespace WMI.Search.Atom.Reuse
open WMI.RAM WMI.Search.Cross WMI.Search.Splice
variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}
variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}
variable {x : Token} {P : Skeleton}

def inspect : List Op :=
  [.load 15 11,.alu .add 11 11 13,.load 16 11,.alu .add 11 11 13,
   .alu .sub 12 12 13,.lit 17 12,.alu .lt 15 15 17]

def tick := Cmd.seq (block inspect) (.branch 15 .skip (block erase))
def sweep := Cmd.loop 12 tick
def seed : List Op := [.mov 11 0,.mov 12 1,.lit 13 1,.lit 14 0,.lit 18 8,.lit 19 3]
def wipe := Cmd.seq (block seed) sweep

theorem check (cur : Cursor J s p (ts.length+1)) (input : Input J s p d desc (x::ts))
    (width : 30<2^b) :
    let t := execute inspect s
    Cursor J t (p+2) ts.length ∧ t.mem=s.mem ∧
      t.reg 16=word b (tag x).2 ∧
      t.reg 15=word b (if (tag x).1 < 12 then 1 else 0) := by
  have fit := input.fit
  have gap := input.gap
  have room := input.fits
  rw [List.length_cons] at room
  intro t
  refine ⟨⟨cur.base,?_,?_,cur.unit,cur.zero,cur.stride,cur.off⟩,rfl,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 11) (s.reg 13)) (s.reg 13)=_
    rw [cur.src,cur.unit,Parser.add,Parser.add]
  · change Bin.eval .sub (s.reg 12) (s.reg 13)=_
    rw [cur.left,cur.unit,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  · change s.mem (Bin.eval .add (s.reg 11) (s.reg 13))=_
    rw [cur.src,cur.unit,Parser.add]
    exact input.stream.2.1
  · change Bin.eval .lt (s.mem (s.reg 11)) (word b 12)=_
    have small : (tag x).1<2^b := by
      cases x with
      | keep e => exact (Parser.kind_le e).trans_lt (by omega)
      | plain v | cross v =>
        have le : Emit.knd v ≤ 6 := by rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;> simp [Emit.knd]
        simp only [tag];omega
    rw [cur.src,input.stream.1,Bin.eval,word_exact small,word_exact (by omega)]

theorem iteration (cur : Cursor J s p (ts.length+1))
    (input : Input J s p d desc (x::ts)) (width : 30<2^b) :
    ∃ t k, Exec tick s k t ∧ k≤18 ∧ Cursor J t (p+2) ts.length ∧
      Delta J s t ∧ ∀ v, relevant J v x → t.mem (word b (index J v))=word b 0 := by
  obtain ⟨post,mem,lab,flag⟩ := check cur input width
  let u := execute inspect s
  by_cases small : (tag x).1<12
  · rw [ite_eq_left small] at flag
    have nz : u.reg 15 ≠ word b 0 := by
      rw [show u.reg 15=word b 1 from flag]
      exact Emit.nz (by decide) (by omega)
    exact ⟨_,_,.seq (block_exec inspect s) (.yes nz .skip),by decide,post,
      fun _ => .inl rfl,fun _ hr => False.elim (Nat.not_le_of_gt small hr.1)⟩
  · rw [ite_eq_right small] at flag
    have sm : (tag x).2<J.n := by
      have h := input.headers x (List.mem_cons_self ..)
      cases x with
      | keep e => exact False.elim (small (Nat.lt_succ_of_le (Parser.kind_le e)))
      | plain | cross => exact h.1
    obtain ⟨finished,frame⟩ := effect post lab
    obtain ⟨diff,clearAll⟩ := wiped u sm (input.gap.trans_lt input.fit)
    refine ⟨_,_,.seq (block_exec inspect s) (.no flag (block_exec erase u)),by decide,
      finished,?_,?_⟩
    · intro w
      rw [frame]
      exact diff w
    · intro v hv
      rw [frame]
      exact clearAll v hv.2.1

theorem run (cur : Cursor J s p ts.length)
    (input : Input J s p d desc ts) (width : 30<2^b) :
    ∃ t k, Exec sweep s k t ∧ k≤20*ts.length+1 ∧
      Delta J s t ∧ fresh J t ts := by
  induction ts generalizing p s with
  | nil =>
    exact ⟨_,_,.stop cur.left,by simp,fun _ => .inl rfl,by simp [fresh]⟩
  | cons x xs ih =>
    have fit := input.fit
    have gap := input.gap
    have room := input.fits
    rw [List.length_cons] at room
    have more : s.reg 12≠word b 0 := by
      rw [cur.left,List.length_cons];exact Emit.nz (by omega) (by omega)
    obtain ⟨u,k,go,price,post,fr,head⟩ := iteration cur input width
    have out : Out J s u d [] := ⟨trivial,fun w hw _ => fr.frame w hw⟩
    have rest := input.tail out (by simp [fit])
    obtain ⟨v,j,walk,cost,delta,h⟩ := ih post rest
    refine ⟨v,_,.more more go walk,by rw [List.length_cons];omega,fr.chain delta,?_⟩
    intro w z hz rel
    rcases List.mem_cons.mp hz with rfl|old
    · exact delta.keep (head w rel)
    · exact h w _ old rel

theorem keep (go : Exec wipe s n t) (i : Reg) (hi : i.val<6 ∨ 19 < i.val) :
    t.reg i=s.reg i := by
  have ne (j : Reg) (h : 6≤j.val ∧ j.val≤19) : i≠j := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value go
  simp only [wipe,seed,sweep,tick,inspect,erase,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Atom.Reuse
