import WMI.PivotRegister

/-!
# Fresh target masks at digit or Step boundaries

The left pass tests each current free-slot label against the ordinary
tag bound. The right pass sets every basic target live. These linear
passes run once per Step, never once per successful path.
-/
namespace WMI.PivotCache.Rebase.ResetMask
open WMI.RAM WMI.Search WMI.Packed.Walk
variable {b a p r n j m k D : ℕ} {s t v : State b}

def reset (basic : Bool) : List Op :=
  (if basic then [.store 51 54]
   else [.load 55 50,.alu .lt 55 55 53,.store 51 55]) ++
    [.alu .add 50 50 54,.alu .add 51 51 54,.alu .sub 52 52 54]

def begin : List Op :=
  [.alu .add 50 100 102,.mov 51 167,.mov 52 140,.mov 53 140,.lit 54 1]

def code := Cmd.seq (block begin) (.seq (.loop 52 (block (reset false)))
  (.seq (.op (.mov 52 102)) (.loop 52 (block (reset true)))))

structure Args (s : State b) (p a n m : ℕ) : Prop where
  src : s.reg 50=word b p
  dst : s.reg 51=word b a
  count : s.reg 52=word b m
  bound : s.reg 53=word b n
  one : s.reg 54=word b 1

def value (basic : Bool) (s : State b) (p n : ℕ) :=
  if basic then word b 1 else Bin.eval .lt (s.mem (word b p)) (word b n)

theorem one (H : Args s p a n (m+1)) (hm : m+1<2^b) (basic : Bool) :
    let t := execute (reset basic) s
    Args t (p+1) (a+1) n m ∧
      t.mem=(s.write (word b a) (value basic s p n)).mem := by
  intro t
  have src : Bin.eval .add (s.reg 50) (s.reg 54) = word b (p+1) := by rw [H.src,H.one,wAdd]
  have dst : Bin.eval .add (s.reg 51) (s.reg 54) = word b (a+1) := by rw [H.dst,H.one,wAdd]
  have cnt : Bin.eval .sub (s.reg 52) (s.reg 54) = word b m := by
    rw [H.count,H.one,wSub hm (by omega),Nat.add_sub_cancel]
  cases basic
  · refine ⟨⟨src,dst,cnt,H.bound,H.one⟩,?_⟩
    change (s.write (s.reg 51) (Bin.eval .lt (s.mem (s.reg 50)) (s.reg 53))).mem = _
    rw [H.dst,H.src,H.bound];rfl
  · refine ⟨⟨src,dst,cnt,H.bound,H.one⟩,?_⟩
    change (s.write (s.reg 51) (s.reg 54)).mem = _
    rw [H.dst,H.one];rfl

def ticks (basic : Bool) (m : ℕ) := (2+(reset basic).length)*m+1

theorem run (basic : Bool) (H : Args s p a n m)
    (fit : a+m<2^b) (low : basic=true ∨ p+m≤a) :
    ∃ t, Exec (.loop 52 (block (reset basic))) s (ticks basic m) t ∧
      Args t (p+m) (a+m) n 0 ∧ Parser.Frame s t a m ∧
      (∀ i, i<m → t.mem (word b (a+i))=value basic s (p+i) n) := by
  induction m generalizing s p a with
  | zero =>
    refine ⟨s,.stop H.count,H,fun _ _ => rfl,?_⟩
    simp
  | succ m ih =>
    let v := execute (reset basic) s
    obtain ⟨V,F⟩ := one H (by omega) basic
    have mem : v.mem=(s.write (word b a) (value basic s p n)).mem := F
    obtain ⟨t,go,W,R,U⟩ := ih V (by omega) (by rcases low with hl|hl; exact .inl hl; exact .inr (by omega))
    have pos : s.reg 52≠word b 0 := by rw [H.count]; exact wNonzero (by omega) (by omega)
    rw [show ticks basic (m+1) = 1+(reset basic).length+1+ticks basic m by
      unfold ticks;rw [Nat.mul_add,Nat.mul_one];omega]
    rw [show p+1+m=p+(m+1) by omega,show a+1+m=a+(m+1) by omega] at W
    refine ⟨t,.more pos (block_exec _ _) go,W,?_,?_⟩
    · intro x hx
      rw [R _ (by omega),mem]
      apply State.write_ne
      intro eq
      have val := congrArg Fin.val eq
      rw [word_exact (by omega)] at val
      omega
    · rintro (_|i) hi
      · simp only [Nat.add_zero]
        rw [R _ (.inl (by rw [word_exact (by omega)];omega)),mem,State.write_eq]
      · rw [show a+i.succ=a+1+i by omega,U i (by omega),show p+i.succ=p+1+i by omega]
        cases basic
        · have bound := low.resolve_left (by decide)
          have ne : word b (p+1+i)≠word b a := by
            intro eq
            have val := congrArg Fin.val eq
            rw [word_exact (by omega),word_exact (by omega)] at val
            omega
          simp only [value,F,State.write_ne _ _ ne]
        · rfl

def length (r n : ℕ) := 5+((8*n+1)+(1+(6*r+1)))

theorem executeBoth (src : s.reg 100=word b p) (rows : s.reg 102=word b r)
    (cols : s.reg 140=word b n) (dst : s.reg 167=word b a)
    (fit : a+(n+r)<2^b) (low : p+r+n≤a) :
    ∃ t, Exec code s (length r n) t ∧
      Parser.Frame s t a (n+r) ∧
      (∀ i, i<n → t.mem (word b (a+i))=Bin.eval .lt (s.mem (word b (p+r+i))) (word b n)) ∧
      (∀ i, i<r → t.mem (word b (a+(n+i)))=word b 1) ∧
      (∀ i : Reg, 93 ≤ i.val → t.reg i=s.reg i) := by
  let v := execute begin s
  have H : Args v (p+r) a n n := by
    refine ⟨?_,dst,cols,cols,rfl⟩
    change Bin.eval .add (s.reg 100) (s.reg 102)=_
    rw [src,rows,wAdd]
  obtain ⟨w,go,W,f,L⟩ := run false H (by omega) (.inr low)
  have rw' := (Move.Preserves.value (Exec.seq (block_exec begin s) go)
    (z:=102) (by decide)).trans rows
  let y := w.put 52 (w.reg 102)
  have B : Args y (p+r+n) (a+n) n r := ⟨W.src,W.dst,rw',W.bound,W.one⟩
  obtain ⟨t,go',_,g,R⟩ := run true B (by omega) (.inl rfl)
  have he : Exec code s (length r n) t :=
    .seq (block_exec begin s) (.seq go (.seq .op go'))
  refine ⟨t,he,?_,?_,?_,?_⟩
  · intro x hx
    exact (g x (by omega)).trans (f x (by omega))
  · intro i hi
    exact (g _ (.inl (by rw [word_exact (by omega)];omega))).trans (L i hi)
  · intro i hi
    rw [←Nat.add_assoc]
    exact R i hi
  · intro i hi
    have nz (j : Reg) (hj : j.val<93) : i≠j := fun h => by subst i;omega
    apply Move.Preserves.value he
    simp only [code,begin,reset,Bool.false_eq_true,ite_true,ite_false,Move.Preserves,
      block,List.cons_append,List.nil_append]
    repeat' first | constructor | exact nz _ (by decide)


open WMI.Contract WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Twin
variable {F : Type} [Field F] {i d lo tt addr out Q defic : ℕ}
  {A : Problem F r n} {mm : Match A d (i+1)} {u z : Solver.Phase mm}
  {B : Twin.Book F r n}

theorem fresh (H : Register.StateOut s r n defic lo tt addr out Q)
    (U : Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B u)
    (L : PivotCache.Labels.Image s (SlotsInit.index false r n)
      (SlotsInit.inv false r n) (B.layout false).labels)
    (initial : u.q.mask = u.p.freshMask u.q.labels)
    (tags : u.NormalTags) (len : u.q.labels.length=n+r)
    (gap : SlotsInit.stop r n ≤ addr) (fit : addr+5+(n+r+r)<2^b) :
    ∃ t, Exec code s (length r (n+r)) t ∧ Mark.Image t (addr+5) u ∧
      Register.StateOut t r n defic lo tt addr out Q ∧
      Parser.Frame s t (addr+5) (n+r+r) := by
  have low : SlotsInit.index false r n + r + (n+r) ≤ addr+5 := by
    have hh := (SlotsInit.bounds false r n).2.trans gap
    unfold Seed.cols at hh
    omega
  obtain ⟨t,run,fr,left,right,pin⟩ := executeBoth H.args.labels H.args.rows H.args.limit H.mask fit low
  refine ⟨t,run,⟨?_,?_⟩,⟨?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,fr⟩
  · intro j
    have read : s.mem (word b (SlotsInit.index false r n + r + (finSumFinEquiv j).val)) =
        word b (u.p.tag (u.q.v₀.free j)) := by
      rw [U.tags,←U.left.free,Nat.add_assoc]
      exact L.fwd (.inr (finSumFinEquiv j))
    have bound : u.p.tag (u.q.v₀.free j) < 2^b := by
      rw [U.tags]
      have hj := (Seed.index r n (u.q.v₀.free j)).isLt
      unfold Seed.cols at hj
      omega
    rw [left _ (finSumFinEquiv j).isLt,read,initial,Bin.eval,word_exact bound,word_exact (show n+r<2^b by omega)]
    simp only [freshMask,lookup_tag u.p u.q.hl,Option.map_some,Option.getD_some,Mark.active]
    cases e : u.q.v₀.free j with
    | inl x => rw [ite_eq_left (by rw [←len];exact tags.1 x)];rfl
    | inr j => rw [ite_eq_right (by rw [tags.2,len];omega)];rfl
  · intro j
    rw [right _ j.isLt,initial]
    rfl
  · exact (fr _ (.inl (by rw [word_exact (by omega)];omega))).trans H.image
  all_goals rw [pin _ (by decide)]
  all_goals first | exact H.args.labels | exact H.args.rows | exact H.args.limit | exact H.args.low |
    exact H.args.dest | exact H.args.deficit | exact H.args.top | exact H.args.keys | exact H.args.cut | exact H.lhs | exact H.rhs | exact H.queue | exact H.head | exact H.mask

end WMI.PivotCache.Rebase.ResetMask
