import WMI.SearchCutoffProbe
import WMI.PackedWalk

/-! # Checked monotone predecessor cursor for sparse Step separators

Cuts are resident two-word records. This read-only subroutine consumes
each eligible record exactly once, leaving a cursor on the first cut
above the query. Its bound charges successful advances separately from
the single terminating comparison; caller reuse of the cursor, rather
than repeating the scan, obtains linear total work. -/
namespace WMI.Search.LeafCursor
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b p k best target : ℕ} {s t : State b}

def probe : List Op := [.load 58 53,.alu .lt 59 56 58]
def keep : List Op := [.mov 55 58,.alu .add 53 53 52,.alu .sub 54 54 51,.mov 57 54]
def body : Cmd := .seq (block probe) (.branch 59 (.op (.lit 57 0)) (block keep))
def loop : Cmd := .loop 57 body
def command : Cmd := .seq (.op (.mov 57 54)) loop

structure Args (s : State b) (p k best target : ℕ) : Prop where
  atCut : s.reg 53=word b p
  left : s.reg 54=word b k
  best : s.reg 55=word b best
  ask : s.reg 56=word b target
  one : s.reg 51=word b 1
  two : s.reg 52=word b 2

def Tape (s : State b) (p : ℕ) (xs : List ℕ) :=
  ∀ j : Fin xs.length, xs[j]<2^b ∧ s.mem (word b (p+2*j.val))=word b xs[j]

private theorem tape_tail {x : ℕ} {xs : List ℕ} (H : Tape s p (x::xs)) :
    Tape s (p+2) xs := by
  intro j
  have u := H j.succ
  have eq : p+2+2*j.val=p+2*j.succ.val := by rw [Fin.val_succ,Nat.mul_add];omega
  rw [eq]
  exact u

theorem saves (j : Reg) (h : j.val<53 ∨ j=56 ∨ 59<j.val) : Rows.saves j command=true := by
  have ne (x : Reg) (hx : 53≤x.val ∧ x.val≤59 ∧ x≠56) : j≠x := by
    intro eq;subst x
    rcases h with h|h|h
    · omega
    · exact hx.2.2 h
    · omega
  simp [command,loop,body,probe,keep,Rows.saves,Rows.silent,block,
    ne 53 (by decide),ne 54 (by decide),ne 55 (by decide),ne 57 (by decide),
    ne 58 (by decide),ne 59 (by decide)]

private theorem inspect {x : ℕ} {xs : List ℕ}
    (A : Args s p (x::xs).length best target) (T : Tape s p (x::xs))
    (ht : target<2^b) :
    let u := execute probe s
    u.reg 58=word b x ∧ u.reg 59=word b (if target<x then 1 else 0) := by
  intro u
  have hx : x<2^b := (T 0).1
  have at0 : s.mem (word b p)=word b x := by simpa using (T 0).2
  refine ⟨?_,?_⟩
  · change s.mem (s.reg 53)=_
    rw [A.atCut,at0]
  · change Bin.eval .lt (s.reg 56) (s.mem (s.reg 53))=_
    rw [A.ask,A.atCut,at0,Bin.eval,word_exact ht,word_exact hx]

private theorem recurse {xs : List ℕ} (A : Args s p xs.length best target)
    (H : s.reg 57=word b xs.length) (T : Tape s p xs)
    (stepFit : xs.length<2^b) (ht : target<2^b) (hw : 1<2^b)
    (ord : xs.Pairwise (·≤·)) :
    ∃ t tick passed rest, xs=passed++rest ∧
      Exec loop s tick t ∧ tick≤8+9*passed.length ∧
      (∀ x∈passed, x≤target) ∧ (∀ x∈rest, target<x) ∧
      Args t (p+2*passed.length) rest.length (passed.getLastD best) target ∧
      t.mem=s.mem := by
  induction xs generalizing s p best with
  | nil => exact ⟨s,1,[],[],rfl,.stop H,by decide,by simp,by simp,A,rfl⟩
  | cons y ys ih =>
    let u := execute probe s
    have ⟨hkey,compare⟩ := inspect A T ht
    have run₀ : Exec (block probe) s 2 u := block_exec _ _
    have go : s.reg 57≠word b 0 := H ▸ wNonzero stepFit (Nat.succ_pos _)
    rcases lt_or_ge target y with out | take
    · let v := u.put 57 (word b 0)
      have yes : u.reg 59≠word b 0 := by rw [compare,ite_eq_left out];exact wNonzero hw Nat.zero_lt_one
      have quiet : v.reg 57=word b 0 := rfl
      have tail : Exec (.op (.lit 57 0)) u 1 v := .op
      have run : Exec loop s 8 v := .more go (.seq run₀ (.yes yes tail)) (.stop quiet)
      have B : Args v p (y::ys).length best target := ⟨A.atCut,A.left,A.best,A.ask,A.one,A.two⟩
      refine ⟨v,8,[],y::ys,rfl,run,by decide,by simp,?_,B,rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact out
      · exact out.trans_le ((List.pairwise_cons.mp ord).1 z mem)
    · let v := execute keep u
      have yes : u.reg 59=word b 0 := by rw [compare,ite_eq_right (not_lt_of_ge take)]
      have B : Args v (p+2) ys.length y target := by
        refine ⟨?_,?_,hkey,A.ask,A.one,A.two⟩
        · change Bin.eval .add (s.reg 53) (s.reg 52)=_
          rw [A.atCut,A.two,wAdd]
        · change Bin.eval .sub (s.reg 54) (s.reg 51)=_
          rw [A.left,A.one,wSub stepFit (Nat.succ_pos _)]
          rfl
      have rem : v.reg 57=word b ys.length := B.left
      obtain ⟨t,tick,passed,rest,split,run,pay,ok,waiting,C,mem⟩ :=
        ih B rem (tape_tail T) (by rw [List.length_cons] at stepFit;omega) (List.pairwise_cons.mp ord).2
      refine ⟨t,9+tick,y::passed,rest,congrArg (List.cons y) split,
        .more go (.seq run₀ (.no yes (block_exec _ _))) run,?_,?_,waiting,?_,mem⟩
      · rw [List.length_cons]
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact take
        · exact ok z h
      · have pointer : p+2*(y::passed).length=p+2+2*passed.length := by
          rw [List.length_cons,Nat.mul_succ];omega
        have last : (y::passed).getLastD best=passed.getLastD y := by cases passed <;> rfl
        rw [pointer,last]
        exact C

theorem advance {xs : List ℕ} (A : Args s p xs.length best target) (T : Tape s p xs)
    (stepFit : xs.length<2^b) (ht : target<2^b) (hw : 1<2^b)
    (ord : xs.Pairwise (·≤·)) :
    ∃ t tick passed rest, xs=passed++rest ∧
      Exec command s tick t ∧ tick≤9+9*passed.length ∧
      (∀ x∈passed, x≤target) ∧ (∀ x∈rest, target<x) ∧
      Args t (p+2*passed.length) rest.length (passed.getLastD best) target ∧
      t.mem=s.mem := by
  let u := s.put 57 (s.reg 54)
  have B : Args u p xs.length best target := ⟨A.atCut,A.left,A.best,A.ask,A.one,A.two⟩
  obtain ⟨t,tick,passed,rest,spl,run,pay,ok,wait,out,mem⟩ :=
    recurse B (u.put_eq 57 _ ▸ A.left) T stepFit ht hw ord
  exact ⟨t,1+tick,passed,rest,spl,.seq .op run,by omega,ok,wait,out,mem⟩

end WMI.Search.LeafCursor
