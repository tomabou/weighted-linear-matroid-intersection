import WMI.SearchDualDispatch

/-!
# Computing the normalized right cap without a division instruction

r165 addresses a persistent record [r,n,corrected clock]. r170 holds
the current cap. Only registers 81..86 and 90,91 are changed. The
number of successful subtractions is exactly the rounded-up cap.
-/
namespace WMI.Search.Trials
open WMI.RAM WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b r n h i f a d p q x y z j k l : ℕ} {s t u : State b}

def prep : List Op :=
  [.mov 90 170,.lit 91 0,.lit 81 1,.load 82 165,.alu .add 83 165 81,.load 83 83,
   .alu .mul 84 83 90,.alu .add 84 84 82,.alu .sub 84 84 81,.alu .sub 85 82 81,
   .alu .lt 86 85 84]
def iter : List Op :=
  [.alu .sub 84 84 82,.alu .add 91 91 81,.alu .lt 86 85 84]
def divide : Cmd := .loop 86 (block iter)
def caps := Cmd.seq (block prep) divide

theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.mul_mod]

theorem nz (h : 1 < 2^b) : word b 1 ≠ word b 0 := by
  intro he
  have hv := congrArg Fin.val he
  rw [word_exact h,word_val,Nat.zero_mod] at hv
  contradiction

theorem lt (hx : x < 2^b) (hy : y < 2^b) :
    Bin.eval .lt (word b x) (word b y) = word b (if x < y then 1 else 0) := by
  rw [Bin.eval,word_exact hx,word_exact hy]

structure Quotient (s : State b) (r x q : ℕ) : Prop where
  positive : 0 < r
  one : s.reg 81=word b 1
  divisor : s.reg 82=word b r
  reduced : s.reg 85=word b (r-1)
  rem : s.reg 84=word b x
  go : s.reg 86=word b (if r ≤ x then 1 else 0)
  result : s.reg 91=word b q
  small : x < 2^b
  room : r < 2^b

theorem step (args : Quotient s r x q) (h : r ≤ x) :
    Quotient (execute iter s) r (x-r) (q+1) := by
  have pos := args.positive
  have lim := args.small
  have rem : (execute iter s).reg 84=word b (x-r) := by
    change Bin.eval .sub (s.reg 84) (s.reg 82)=_
    rw [args.rem,args.divisor,Parser.sub h lim]
  refine ⟨pos,args.one,args.divisor,args.reduced,rem,?_,?_,by omega,args.room⟩
  · change Bin.eval .lt (s.reg 85) ((execute iter s).reg 84)=_
    rw [args.reduced,rem,lt (by omega) (by omega)];congr 1;split_ifs <;> omega
  · change Bin.eval .add (s.reg 91) (s.reg 81)=_
    rw [args.result,args.one,Parser.add]

theorem quotient (args : Quotient s r x q) :
    ∃ t, Exec divide s (5*(x/r)+1) t ∧ t.reg 91=word b (q+x/r) := by
  induction x using Nat.strong_induction_on generalizing s q with
  | h x ih =>
    have pos := args.positive
    by_cases h : r ≤ x
    · obtain ⟨t,go,count⟩ := ih (x-r) (by omega) (step args h)
      have small := args.room
      rw [Nat.div_eq_sub_div pos h, Nat.mul_add,Nat.mul_one]
      refine ⟨t,?_,?_⟩
      · rw [show 5*((x-r)/r)+5+1=1+iter.length+1+(5*((x-r)/r)+1) by
          change _=1+3+1+_;omega]
        exact .more (by rw [args.go,ite_eq_left h];exact nz (by omega)) (block_exec _ _) go
      · rw [count];congr 1;omega
    · rw [Nat.div_eq_of_lt (by omega : x<r),Nat.mul_zero,Nat.zero_add,Nat.add_zero]
      exact ⟨s,.stop (by rw [args.go,ite_eq_right h]),args.result⟩

theorem prep_ok (pos : 0 < r) (bound : n*h+r < 2^b) (hdr : s.reg 165=word b a)
    (rows : s.mem (word b a)=word b r) (cols : s.mem (word b (a+1))=word b n)
    (current : s.reg 170=word b h) : Quotient (execute prep s) r (n*h+r-1) 0 := by
  have R : (execute prep s).reg 82=word b r := by
    change s.mem (s.reg 165)=_
    rw [hdr,rows]
  have X : (execute prep s).reg 84=word b (n*h+r-1) := by
    change Bin.eval .sub (Bin.eval .add (Bin.eval .mul
      (s.mem (Bin.eval .add (s.reg 165) (word b 1))) (s.reg 170)) (s.mem (s.reg 165)))
      (word b 1)=_
    rw [hdr,Parser.add,cols,current,mul,rows,Parser.add,Parser.sub (by omega) bound]
  have M : (execute prep s).reg 85=word b (r-1) := by
    change Bin.eval .sub ((execute prep s).reg 82) (word b 1)=_
    rw [R,Parser.sub pos (by omega)]
  refine ⟨pos,rfl,R,M,X,?_,rfl,by omega,by omega⟩
  change Bin.eval .lt ((execute prep s).reg 85) ((execute prep s).reg 84)=_
  rw [M,X,lt (by omega) (by omega)];congr 1;split_ifs <;> omega

end WMI.Search.Trials
