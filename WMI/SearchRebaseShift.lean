import WMI.SearchBuildInstall

/-!
# Affine relocation of a directory on each adaptive trial

Each static word is represented by (intercept, slope). A trial writes
its exact addresses by one multiply-add per template word. No data from
a previous trial, including its tape length or reached branch, is used.
-/
namespace WMI.Search.Build.Rebase
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z x y : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {ss : List Seed} {J : Trials.Job} {origin : State b}
variable {R : ℕ → ℕ → ℕ}

def body : List Op :=
  [.load 58 53,.alu .add 53 53 57,.load 59 53,.alu .add 53 53 57,
   .alu .mul 59 59 54,.alu .add 58 58 59,.store 55 58,
   .alu .add 55 55 57,.alu .sub 56 56 57]

def loop := Cmd.loop 56 (block body)

/-- The template is independent of the cap; all variable quantities
must be affine in the common trial shift. -/
def Template (s : State b) (a n : ℕ) (R : ℕ → ℕ → ℕ) :=
  ∀ i<n, ∃ x y, s.mem (word b (a+2*i))=word b x ∧
    s.mem (word b (a+2*i+1))=word b y ∧ ∀ δ, R δ i=x+y*δ

def Written (s : State b) (p n δ : ℕ) (R : ℕ → ℕ → ℕ) :=
  ∀ i<n, s.mem (word b (p+i))=word b (R δ i)

structure Ports (s : State b) (a n δ p : ℕ) : Prop where
  src : s.reg 53=word b a
  lift : s.reg 54=word b δ
  dest : s.reg 55=word b p
  remaining : s.reg 56=word b n
  one : s.reg 57=word b 1

theorem copy (args : Ports s a (n+1) d p)
    (head : s.mem (word b a)=word b x) (next : s.mem (word b (a+1))=word b y)
    (fit : p+(n+1)<2^b) :
    let t := execute body s
    Ports t (a+2) n d (p+1) ∧ t.mem=(s.write (word b p) (word b (x+y*d))).mem := by
  intro t
  refine ⟨⟨?_,args.lift,?_,?_,args.one⟩,?_⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 53) (s.reg 57)) (s.reg 57)=_
    rw [args.src,args.one,Parser.add,Parser.add]
  · change Bin.eval .add (s.reg 55) (s.reg 57)=_
    rw [args.dest,args.one,Parser.add]
  · change Bin.eval .sub (s.reg 56) (s.reg 57)=_
    rw [args.remaining,args.one,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  · change (s.write (s.reg 55) (Bin.eval .add (s.mem (s.reg 53)) (Bin.eval .mul
       (s.mem (Bin.eval .add (s.reg 53) (s.reg 57))) (s.reg 54)))).mem=_
    rw [args.dest,args.src,args.one,args.lift,Parser.add,head,next,mul,Parser.add]

theorem relocate (args : Ports s a n d p) (rom : Template s a n R)
    (lo : a+2*n≤p) (hi : p+n<2^b) :
    ∃ t, Exec loop s (11*n+1) t ∧ Written t p n d R ∧ Parser.Frame s t p n := by
  induction n generalizing a R p s with
  | zero => exact ⟨s,Exec.stop args.remaining,by simp [Written],fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨x,y,m₁,m₂,eq⟩ := rom 0 (by omega)
    obtain ⟨ports,frame⟩ := copy args m₁ m₂ hi
    have suffix : Template (execute body s) (a+2) n (fun δ i => R δ (i+1)) := by
      intro i small
      obtain ⟨w,v,l,r,hv⟩ := rom (i+1) (by omega)
      rw [show a+2*i.succ=a+2+2*i by omega] at l r
      have old (j : ℕ) (hj : j<p) : (execute body s).mem (word b j)=s.mem (word b j) := by
        rw [frame,State.write_ne]
        intro e
        have h := congrArg Fin.val e
        rw [word_exact (by omega),word_exact (by omega)] at h
        omega
      exact ⟨w,v,(old _ (by omega)).trans l,(old _ (by omega)).trans r,hv⟩
    obtain ⟨t,run,wrote,kept⟩ := ih ports suffix (by omega) (by omega)
    have nz : s.reg 56≠word b 0 := by
      rw [args.remaining];exact Emit.nz (by omega) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · have call : Exec loop s (1+body.length+1+(11*n+1)) t :=
        .more nz (block_exec _ _) run
      rwa [show 11*(n+1)+1=1+body.length+1+(11*n+1) by rw [show body.length=9 by rfl];omega]
    · intro i h
      cases i with
      | zero =>
        rw [Nat.add_zero,kept _ (.inl (by rw [word_exact (by omega)];omega)),
          frame,State.write_eq,eq]
      | succ i =>
        rw [show p+(i+1)=p+1+i by omega]
        exact wrote _ (by omega)
    · intro w hw
      rw [kept _ (by omega),frame,State.write_ne]
      intro e;rw [e,word_exact (by omega)] at hw;omega

theorem stable (run : Exec loop s k t) (i : Reg) (hi : i.val<53 ∨ 59 < i.val) :
    t.reg i=s.reg i := by
  apply PivotCache.Move.Preserves.value run
  simp only [loop,body,block,PivotCache.Move.Preserves]
  repeat' first | constructor | rintro rfl;revert hi;decide

end WMI.Search.Build.Rebase
