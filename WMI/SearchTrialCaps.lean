import WMI.SearchTrialDivide

/-! # Saturating retry update and exact normalized caps, divisor-free -/
namespace WMI.Search.Trials
open WMI.RAM WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b r n h i f a d p q x y z j k l : ℕ} {s t u : State b}

structure Header (s : State b) (a r n z : ℕ) : Prop where
  ptr : s.reg 165=word b a
  size : s.mem (word b a)=word b r
  count : s.mem (word b (a+1))=word b n
  top : s.mem (word b (a+2))=word b z

theorem Header.same (header : Header s a r n z) (keep : t.reg 165=s.reg 165)
    (mem : t.mem=s.mem) : Header t a r n z :=
  ⟨keep.trans header.ptr,by rw [mem,header.size],by rw [mem,header.count],by rw [mem,header.top]⟩

theorem divide_mem (go : Exec divide s k t) : t.mem=s.mem := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    cases go with
    | stop => rfl
    | more nz run rest =>
      have hx := ih _ (by omega) rest
      rw [hx]
      cases run with | seq h j =>
        cases h
        cases j with | seq j l =>
          cases j
          cases l with | seq l m =>
            cases l
            cases m
            rfl

theorem normalize (header : Header s a r n z) (cap : s.reg 170=word b h)
    (pos : 0 < r) (bound : n*h+r < 2^b) :
    ∃ t, Exec caps s (12+5*(normal r n h true)) t ∧
      t.reg 90=word b (normal r n h false) ∧ t.reg 91=word b (normal r n h true) ∧
      t.mem=s.mem ∧ ∀ i : Reg, 92 ≤ i.val → t.reg i=s.reg i := by
  obtain ⟨t,go,ct⟩ := quotient (prep_ok pos bound header.ptr header.size header.count cap)
  rw [Nat.zero_add] at ct
  have ex := Exec.seq (block_exec prep s) go
  refine ⟨t,?_,?_,ct,divide_mem (s:=execute prep s) go,?_⟩
  · rw [show 12+5*normal r n h true=prep.length+(5*((n*h+r-1)/r)+1)
          by change 12+5*((n*h+r-1)/r)=11+_;omega]
    exact ex
  · have p : t.reg 90=(execute prep s).reg 90 := PivotCache.Move.Preserves.value go (by decide)
    exact p.trans cap
  · intro i hi
    have ne (j : Reg) (le : j.val < 92) : i ≠ j := by rintro rfl;omega
    apply PivotCache.Move.Preserves.value ex
    simp only [prep,divide,iter,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact ne _ (by decide)

/-- The flag returned by the dispatcher controls the loop. A zero flag
advances the cap, a nonzero flag ends the loop without another attempt. -/
def twice : List Op := [.load 81 165,.alu .add 170 170 170,.alu .lt 82 81 170,.lit 171 1]
def bump := Cmd.seq (block twice) (.branch 82 (.op (.mov 170 81)) .skip)
def decideNext := Cmd.branch 27 (.op (.lit 171 0)) bump
def restore : List Op := [.lit 160 2,.alu .add 160 165 160,.load 160 160]

theorem onReject (header : Header s a r n z) (flag : (s.reg 27).val=0)
    (cap : s.reg 170=word b h) (le : h ≤ r) (bound : 2*r < 2^b) :
    ∃ t k, Exec decideNext s k t ∧ k ≤ 8 ∧ t.mem=s.mem ∧
      t.reg 170=word b (min (2*h) r) ∧ t.reg 171=word b 1 ∧
      ∀ j : Reg, 92 ≤ j.val → j ≠ 170 → j ≠ 171 → t.reg j=s.reg j := by
  let u := execute twice s
  have size : u.reg 81=word b r := by
    change s.mem (s.reg 165)=_
    rw [header.ptr,header.size]
  have hh : u.reg 170=word b (2*h) := by
    change Bin.eval .add (s.reg 170) (s.reg 170)=_
    rw [cap,Parser.add,two_mul]
  have cond : u.reg 82=word b (if r<2*h then 1 else 0) := by
    change Bin.eval .lt (u.reg 81) (u.reg 170)=_
    rw [size,hh,lt (by omega) (by omega)]
  have zero : s.reg 27=word b 0 := by rw [←flag,word_round]
  have same (j : Reg) (hi : 92 ≤ j.val) (n1 : j ≠ 170) (n2 : j ≠ 171) :
      u.reg j=s.reg j := by
    apply PivotCache.Move.Preserves.value (block_exec _ _)
    exact ⟨by rintro rfl;revert hi;decide,n1,by rintro rfl;revert hi;decide,n2,trivial⟩
  by_cases small : r < 2*h
  · rw [ite_eq_left small] at cond
    have one : u.reg 82 ≠ word b 0 := by
      rw [cond];exact nz (by omega)
    refine ⟨_,_,.no zero (.seq (block_exec twice s) (.yes one .op)),by decide,rfl,
      size.trans (by rw [min_eq_right small.le]),rfl,?_⟩
    exact fun j hi n1 n2 => (State.put_ne _ _ n1).trans (same _ hi n1 n2)
  · rw [ite_eq_right small] at cond
    exact ⟨_,_,.no zero (.seq (block_exec twice s) (.no cond .skip)),by decide,rfl,
      hh.trans (by rw [min_eq_left (by omega : 2*h ≤ r)]),rfl,same⟩

theorem restored (header : Header s a r n z) :
    (execute restore s).reg 160=word b z := by
  change s.mem (Bin.eval .add (s.reg 165) (word b 2))=_
  rw [header.ptr,Parser.add,header.top]

end WMI.Search.Trials
