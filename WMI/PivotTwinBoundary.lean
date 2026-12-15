import WMI.PivotTwinStart

/-!
# Actual end-of-step flushes on both dictionaries

The winning branch already calls the eager guard after each pivot.
A miss is different: the two partial remainders, even empty ones, are
both committed before re-pricing. Success by itself never causes this
extra work. The same boundary code may be called at end of scale.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX
variable {F : Type} [Field F] {b q r n g h m k u v : ℕ} {s t : State b}
  {e : F ≃ Fin q} {η : ℝ} {B T : Book F r n} {x : Bool} {P : Engines e η g h}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)} {hb : logUnit n ≤ b}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

def Book.clear (B : Book F r n) := (B.commit false).commit true
def Book.Empty (B : Book F r n) : Prop := ∀ x, B.used x = 0

theorem Book.empty (B : Book F r n) : B.clear.Empty := by
  intro x
  cases x <;> simp [Book.clear,Book.used,Book.commit,Book.put]

omit [Field F] in
theorem Book.clean {B : Book F r n} (h : B.Empty) : B.slack := by
  intro x
  change B.used x < _
  rw [h x]
  exact Nat.succ_pos _

theorem Book.cleared (B : Book F r n) (x : Bool) :
    B.clear.layout x = B.layout x := by
  cases x <;> simp [Book.clear,Book.commit,Book.put]

def Engines.boundary (P : Engines e η g h) :=
  Cmd.seq (Bank.flush (P.cmd false) g) (Bank.flush (P.cmd true) h)

noncomputable def Engines.double (P : Engines e η g h) (r n : ℕ) :=
  P.surcharge false r n + P.surcharge true r n

/-- Permanent slot maps as well as all memory outside both leased
regions are unchanged, in particular the chronological event tape. -/
def Untouched (P : Engines e η g h) (s t : State b) (r n : ℕ) : Prop :=
  ∀ z : Word b, z.val < ptr g n ∨ P.stop r n ≤ z.val → t.mem z = s.mem z

theorem Present.force (H : Present e B s hb g h) (W : P.Fits n b) (x : Bool)
    (hη : 0 ≤ η) :
    ∃ t m, Exec (Bank.flush (P.cmd x) (side g h x)) s m t ∧
      ((m+1:ℕ):ℝ) ≤ P.surcharge x r n ∧
      Present e (B.commit x) t hb g h ∧ Untouched P s t r n ∧ Controls s t := by
  have hr := H.space.pos
  have hn := H.space.rank
  have gap : x = false → endOf q r n g + (n+2)^(P.lease x) ≤ ptr h n := by
    rintro rfl;exact P.gap hr hn
  obtain ⟨t,m,he,clock,T,fr,_,ctrl⟩ := H.flush (P.keep x) (P.pass x) gap (W x)
  have hc : 0 < Seed.cols r n := by unfold Seed.cols;omega
  refine ⟨t,_,he,flush_clock hr (Nat.succ_pos _) hc hη log_cols clock,T,?_,ctrl⟩
  intro z hz
  apply fr
  exact hz.imp (fun lt => lt.trans_le (P.low x n)) (fun hi => (P.high x hr hn).trans hi)

theorem Present.boundary (H : Present e B s hb g h) (W : P.Fits n b) (hη : 0 ≤ η) :
    ∃ t m, Exec P.boundary s m t ∧
      ((m+2:ℕ):ℝ) ≤ P.double r n ∧
      Present e B.clear t hb g h ∧ B.clear.Empty ∧
      Untouched P s t r n ∧ Controls s t := by
  obtain ⟨v,i,he,ci,V,fa,ca⟩ := H.force W false hη
  obtain ⟨t,j,hf,cj,T,fb,cb⟩ := V.force W true hη
  refine ⟨t,i+j,.seq he hf,?_,T,B.empty,
    fun z hz => (fb z hz).trans (fa z hz),fun w hw => (cb w hw).trans (ca w hw)⟩
  rw [show i+j+2=i+1+(j+1) by omega,Nat.cast_add]
  exact add_le_add ci cj

theorem Present.boundary_run (H : Present e B s hb g h)
    (W : P.Fits n b) (hη : 0 ≤ η) (fit : P.boundary.span < 2^b) :
    ∃ t m, RAM.run (compile P.boundary) m (word b 0) s = some t ∧
      (m:ℝ) ≤ P.double r n ∧ Present e B.clear t hb g h ∧ B.clear.Empty ∧
      Untouched P s t r n ∧ Controls s t := by
  obtain ⟨t,m,he,bill,T,empty,fr,ctr⟩ := H.boundary W hη
  exact ⟨t,_,he.run_compile fit,(Nat.cast_le.mpr (by omega)).trans bill,T,empty,fr,ctr⟩

open WMI.GX.Net WMI.GX.Net.Priority WMI.Search WMI.Search.Cut WMI.Search.Emit

variable {E : Type} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : Scale D₀ D₁} {A A' : Stage c L R}
  {es : List Event} {cap lo base keys p : ℕ}

theorem Aligned.clear (C : Aligned π σ τ B A) :
    Aligned π σ τ B.clear A := by
  exact ⟨C.tags,by rw [B.cleared];exact C.left,by rw [B.cleared];exact C.right⟩

def Engines.epoch (P : Engines e η g h) (c : Cmd) :=
  Cmd.seq (P.driver c) (.branch 170 P.boundary .skip)

variable [DecidableEq E] [DecidableEq F] {eg : Engine b A.q.graph}

theorem miss [Fintype E] (H : Present e B s hb g h) (width : P.Fits n b)
    (C : Aligned π σ τ B A)
    (hc : A.Restart A' cap es) (cur : A.q.Cursor lo)
    (feed : Stage.Feed A lo eg s base keys p k)
    (sep : P.stop r n ≤ eg.first) (text : (P.epoch eg.code).span < 2^b) (hη : 0 ≤ η) :
    ∃ t cpu, Exec (P.epoch eg.code) s cpu t ∧
      RAM.run (compile (P.epoch eg.code)) (cpu+1) (word b 0) s = some t ∧
      ((cpu+1:ℕ):ℝ) ≤ Stage.probeCost A lo k eg.fees + P.double r n + 2 ∧
      Present e B.clear t hb g h ∧ B.clear.Empty ∧ Aligned π σ τ B.clear A' ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) (answer (A.liveEntry lo).tape) ∧
      t.reg 170 = word b 1 ∧ t.reg 141 = word b 0 ∧ A'.q.Cursor (t.reg 141).val ∧
      (∀ a : Word b, a.val < ptr g n ∨ (P.stop r n ≤ a.val ∧ a.val < eg.first) →
        t.mem a=s.mem a) := by
  obtain ⟨v,i,he,small,V,C',tape,flag,zero,cur',saved⟩ := restart H C hc cur feed sep
  obtain ⟨t,j,hf,bill,T,z,fr,ctr⟩ := V.boundary width hη
  have nz : v.reg 170 ≠ word b 0 := by rw [flag];have := feed.width;exact wNonzero (by omega) (by decide)
  have run := Exec.seq he (.yes (d:=.skip) nz hf)
  have stable : Saved P v t r n := by
    intro a ha
    apply fr
    rcases ha with ha|ha|ha
    · exact .inl (ha.trans_le ((Nat.le_add_right _ _).trans (H.space.low false)))
    · exact .inl ha.2
    · exact .inr ha
  refine ⟨t,_,run,run.run_compile text,?_,T,z,C'.clear,?_,?_,?_,?_,?_⟩
  · have amount : ((i+1:ℕ):ℝ) ≤ Stage.probeCost A lo k eg.fees := by exact_mod_cast small
    push_cast at amount bill ⊢
    linarith only [amount,bill]
  · obtain ⟨_,_,_,_,inp,_⟩ := feed.events
    have low : eg.first ≤ Emit.tape p r A.q.labels.length :=
      (eg.split.trans feed.arena).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact tape_saved stable (sep.trans low) (inp.low.trans_lt ((Nat.le_add_right _ _).trans_lt inp.high)) tape
  · exact (ctr 170 (by decide)).trans flag
  · exact (ctr 141 (by decide)).trans zero
  · rw [ctr 141 (by decide)]; exact cur'
  · intro a ha
    rcases ha with lt|⟨lo,hi⟩
    · have before : ptr g n ≤ P.stop r n :=
        ((Nat.le_add_right _ 13).trans (Bank.raw_le _ _ _ _ _)).trans (P.priority H.space false)
      exact (fr a (.inl lt)).trans (saved a (lt.trans_le (before.trans sep)))
    · exact (fr a (.inr lo)).trans (saved a hi)

theorem hit [DecidableEq L] [DecidableEq R] (H : Present e B s hb g h)
    (width : P.Fits n b) (sl : B.slack) (C : Aligned π σ τ B A)
    (hc : A.Commit A' cap es) (cur : A.q.Cursor lo)
    (feed : Stage.Feed A lo eg s base keys p k)
    (sep : P.stop r n ≤ eg.first)
    (text : (P.epoch eg.code).span < 2^b)
    (left : s.reg 178 = word b (SlotsInit.inv false r n))
    (right : s.reg 179 = word b (SlotsInit.inv true r n)) (hη : 0 ≤ η) :
    let a := Stage.Receipt.left (A,cap,es)
    let d := Stage.Receipt.right (A,cap,es)
    ∃ T t ops moves, Exec (P.epoch eg.code) s (ops+moves) t ∧
      RAM.run (compile (P.epoch eg.code)) (ops+moves+1) (word b 0) s = some t ∧
      ops ≤ Stage.probeCost A lo k eg.fees + 1 ∧
      Replay P σ τ B a d T moves ∧ (moves:ℝ) ≤ P.upper B a.length ∧
      Present e T t hb g h ∧ T.slack ∧ Aligned π σ τ T A' ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) (answer (A.liveEntry lo).tape) ∧
      t.reg 170 = word b 0 ∧ A'.q.Cursor (t.reg 141).val ∧
      (∀ x, quantity x (A.liveEntry lo).tape + A'.potential (t.reg 141).val x ≤ A.potential lo x) ∧
      Lower s t r n ∧
      (∀ a : Word b, P.stop r n ≤ a.val → a.val < eg.first → t.mem a=s.mem a) := by
  intro a d
  have htxt : (producer eg.code).span < 2^b := by
    simp only [Engines.epoch,Engines.driver,Emit.driver,Cmd.span] at text
    omega
  obtain ⟨T,t,cpu,moves,he,hcpu,M,Z,sl',C',tape,flag,_,_,_,next,pay,low,save⟩ :=
    commit H width sl C hc cur feed sep htxt left right
  have run : Exec (P.epoch eg.code) s (cpu+2+moves) t := by
    rw [show cpu+2+moves=cpu+(1+moves)+(1+0) by omega]
    exact .seq he (.no flag .skip)
  obtain ⟨bill,_,_,len⟩ := M.charge sl H.space.pos H.space.rank hη
  rw [←len] at bill
  exact ⟨T,t,cpu+2,moves,run,run.run_compile text,by omega,M,bill,Z,sl',C',tape,flag,
    next,pay,low,save⟩

end WMI.PivotCache.Twin
