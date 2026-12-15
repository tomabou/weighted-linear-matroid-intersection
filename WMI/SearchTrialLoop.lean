import WMI.SearchTrialAdvance

/-!
# Retry is a branch on the actual acceptance bit

Neither the number of trials, nor the accepting cap, nor a path
length is given to the loop. The induction bound is for verification;
it does not occur in the command.
-/
namespace WMI.Search.Trials
open WMI.RAM WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b r n h i f a d p q x y z j k l : ℕ} {s t u : State b}
variable {g : Frozen} {ss : List Seed} {run : Cmd} {origin : State b}
variable {J : Job} {ts : List Tick}

def real (g : Frozen) (ss : List Seed) (c : Budget) := epoch c g.dag ss [] []

theorem walk (ok : Safe J b (reference g.dag ss [] []))
    (head : Header origin J.header J.r J.n J.top) (queue : origin.reg 163=word b J.queue)
    (go : Trial run J origin g ss)
    (live : Live J origin s (capAt J.r i)) (flag : s.reg 171=word b 1)
    (cover : J.r ≤ 2^(i+f)) :
    let ts := reference g.dag ss [] []
    ∃ t k j, Exec (repeatTrials run) s k t ∧ k+spent J i ≤ spent J (j+1)+1 ∧
      Complete J origin t (capAt J.r j) ts ∧ i ≤ j ∧ j ≤ i+f ∧
      retry J.r J.n (real g ss) i f = some (capAt J.r j,answer ts) ∧
      ∀ l, i ≤ l → l < j → 2^l < J.r := by
  intro ts
  induction f generalizing s i with
  | _ =>
    have width := ok.width
    have nz' : s.reg 171 ≠ word b 0 := by rw [flag];exact nz (by omega)
    have pos : 0 < capAt J.r i := lt_min (Nat.pow_pos (by decide)) ok.positive
    have hi : capAt J.r i ≤ J.r := min_le_right _ _
    have bound : J.n*capAt J.r i+J.r < 2^b := by
      have := Nat.mul_le_mul_left J.n hi
      have := ok.bound
      omega
    obtain ⟨u,div,c0,c1,mem,reg⟩ := normalize (live.header ok head) live.2 ok.positive bound
    have live' : Live J origin u (capAt J.r i) :=
      ⟨⟨fun w hw => (congrFun mem w).trans (live.1.mem _ hw),
        fun r hr pass => (reg r hr).trans (live.1.keep r hr pass)⟩,
        (reg _ (by decide)).trans live.2⟩
    obtain ⟨v,cpu,ex,le,res,cap,q,addr,fr,lease⟩ := go _ pos hi u live' c0 c1
    by_cases fit : fits (normal J.r J.n (capAt J.r i)) ts
    · have done : real g ss (normal J.r J.n (capAt J.r i))=some (answer ts) := by
        unfold real;rw [epoch_exact,commit_formula,ite_eq_left fit]
      unfold real at done
      rw [done] at res
      obtain ⟨next,endAt,success⟩ := complete ok head queue pos hi live' res cap q addr fr
      refine ⟨_,_,i,.more nz' (.seq div (.seq ex next)) (.stop endAt),?_,success,
        le_rfl,by omega,?_,by intros;omega⟩
      · rw [spent,per];omega
      · rw [retry];simp only [real,done,Option.map_some]
    · have lt : 2^i < J.r := by
        by_contra! ge
        rw [capAt,min_eq_right ge] at fit
        exact fit (normal_enough ok.positive ts ok.left ok.right)
      have bad : epoch (normal J.r J.n (capAt J.r i)) g.dag ss [] []=none := by
        rw [epoch_exact,commit_formula,ite_eq_right fit]
      rw [bad] at res
      have lt' : capAt J.r i < J.r := lt_of_le_of_lt (min_le_left _ _) lt
      obtain ⟨w,m,bump,bm,new,again⟩ := advance ok head pos lt' live' res cap addr (lease lt')
      rw [←capAt_next] at new
      first
      | rw [Nat.add_zero] at cover;omega
      | rename_i f ih
        obtain ⟨t,k,j,tail,cost,done,lb,ub,ans,prev⟩ :=
          ih new again (by rw [show i+1+f=i+(f+1) by omega];exact cover)
        rw [spent,per] at cost
        refine ⟨_,_,j,.more nz' (.seq div (.seq ex bump)) tail,by omega,done,by omega,by omega,?_,?_⟩
        · rw [retry];simp only [real,bad];exact ans
        · intro l hl lu
          by_cases eq : l=i
          · exact eq.symm ▸ lt
          · exact prev _ (by omega) lu


theorem launch (ok : Safe J b (reference g.dag ss [] []))
    (head : Header s J.header J.r J.n J.top) (queue : s.reg 163=word b J.queue)
    (go : Trial run J s g ss) :
    let ts := reference g.dag ss [] []
    ∃ t cpu j, Exec (code run) s cpu t ∧ cpu ≤ spent J (j+1)+6 ∧ j ≤ J.r.log2+1 ∧
      doubling J.r J.n g.dag ss [] []=some (capAt J.r j,answer ts) ∧
      (∀ l < j, 2^l < J.r) ∧ Parser.Input t (J.output (capAt J.r j)) J.queue (answer ts) ∧
      (t.reg 160).val=J.top ∧ ∀ z : Word b, z.val<J.base → t.mem z=s.mem z := by
  intro ts
  have init : Live J s (execute start s) (capAt J.r 0) := by
    rw [show capAt J.r 0=1 from min_eq_left ok.positive]
    refine ⟨⟨fun _ _ => rfl,?_⟩,rfl⟩
    rintro r _ ⟨pass,ne⟩
    have no : r ≠ 171 := by rintro rfl;revert pass;unfold shield;decide
    exact (State.put_ne _ _ no).trans (State.put_ne _ _ ne)
  obtain ⟨v,k,j,path,cost,⟨inp,hdr,_,frame⟩,_,le,done,prev⟩ :=
    walk (f:=J.r.log2+1) ok head queue go init rfl
      (by rw [Nat.zero_add];exact Nat.lt_log2_self.le)
  let t := execute restore v
  refine ⟨t,_,j,.seq (block_exec _ _) (.seq path (block_exec _ _)),?_,by omega,done,
    fun i hi => prev i (Nat.zero_le _) hi,⟨?_,inp.ptr,inp.base,inp.todo,inp.low,inp.high,
      inp.width⟩,?_,frame⟩
  · change 2+(k+3) ≤ _
    omega
  · exact inp.tape.frame (fun _ _ => rfl) inp.low ((Nat.le_add_right _ _).trans_lt inp.high)
  · unfold t;rw [restored hdr,word_exact ok.clock]

theorem spent_eq (J : Job) (j : ℕ) : spent J j =
    ∑ i ∈ Finset.range j, per J (capAt J.r i) := by
  induction j with
  | zero => simp [spent]
  | succ i ih => rw [spent,ih,Finset.sum_range_succ]

end WMI.Search.Trials
