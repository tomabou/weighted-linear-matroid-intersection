import WMI.PivotTwinQueue
import WMI.SearchStackPorts
import WMI.SearchSeedCold
import WMI.GXBuffers

/-!
# Linking a live stage to the numerical queue

The controller uses permanent tag words and two inverse arrays, not
priority values, to translate an accepted path into slot updates. The
two images below couple both numerical matrices and permutations to the
actual GX stage. No values of updated shadow queues or price data are
asserted by this interface.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut WMI.Search.Emit
variable {F : Type} [Field F] {b q r n g h lo k u p d cap base keys : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B T : Book F r n} {x : Bool} {P : Engines e η g h}
  {L R E : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : Scale D₀ D₁} {A A' : Stage c L R}
  {es : List Event}

structure Aligned (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (σ : L ≃ Fin (n+r))
    (τ : R ≃ Fin (n+r)) (B : Book F r n) (A : Stage c L R) : Prop where
  tags : ∀ i, A.p.tag i = (π i).val
  left : View π σ (B.layout false) A.q.v₀
  right : View π τ (B.layout true) A.q.v₁

theorem first_aligned [DecidableEq F] {a : Problem F r n} (ha : a.admissible d) :
    Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv
      (firstBook ha) (SeedRAM.ColdStart.start ha) := by
  refine ⟨SeedRAM.ColdStart.tags ha,⟨fun i => SlotsInit.copy i,fun j => SlotsInit.label j,?_⟩,
    ⟨fun i => SlotsInit.copy i,fun j => SlotsInit.label j,?_⟩⟩
  · intro i j
    change (Boot.first ha).initial.A₀ i ((Seed.index r n).symm (Seed.index r n j)) = _
    rw [Equiv.symm_apply_apply];rfl
  · intro i j
    change (Boot.first ha).initial.A₁ i ((Seed.index r n).symm (Seed.index r n j)) = _
    rw [Equiv.symm_apply_apply];rfl

theorem Engines.priority (P : Engines e η g h) (H : Space q r n g h) (x : Bool) :
    endOf q r n (side g h x) ≤ P.stop r n :=
  (Nat.le_add_right _ _).trans (P.high x H.pos H.rank)

theorem Engines.arrays (P : Engines e η g h) (H : Space q r n g h) :
    SlotsInit.stop r n ≤ P.stop r n :=
  (H.low true).trans (((Nat.le_add_right _ 13).trans
    (Bank.raw_le _ _ _ _ _)).trans (P.priority H true))

theorem Present.saved (H : Present e B s hb g h)
    (fr : ∀ a : Word b, a.val < P.stop r n → t.mem a = s.mem a) :
    Present e B t hb g h := by
  have hl : 1 < P.stop r n :=
    H.space.header.trans_le ((Nat.le_add_right _ _).trans (P.arrays H.space))
  have h1 : 1 < 2^b := by have : b < 2^b := Nat.lt_two_pow_self;unfold logUnit at hb;omega
  exact H.frame ⟨fr _ (by rw [word_exact (by omega)];omega),fr _ (by rw [word_exact h1];exact hl)⟩
    (fun a _ hi => fr _ (hi.trans_le (P.arrays H.space)))
    (fun x a _ hi => fr _ (hi.trans_le (P.priority H.space x)))

theorem Present.bank {Y : Type} {a : Y ≃ Fin (Seed.cols r n)}
    {z : Layout Y L F r} {tag : Y → ℕ}
    (H : Present e B s hb g h) (fit : P.stop r n ≤ u)
    (C : View a σ (B.layout x) z) (tags : ∀ i, tag i = (a i).val) :
    WMI.Search.Parser.Bank s (SlotsInit.inv x r n) u
      (tag ∘ z.basic) (tag ∘ z.free) σ := by
  have low : SlotsInit.inv x r n + (r+(n+r)) ≤ u := by
    have h := (SlotsInit.bounds x r n).2.trans ((P.arrays H.space).trans fit)
    unfold SlotsInit.inv
    change SlotsInit.index x r n + Seed.cols r n + Seed.cols r n ≤ u
    omega
  apply WMI.Search.Parser.Bank.of_labels (H.image x) low
  · intro i; exact (congrArg Fin.val (C.basic i)).trans (tags _).symm
  · intro j; exact (congrArg Fin.val (C.free j)).trans (tags _).symm

variable [DecidableEq E] [DecidableEq F] [DecidableEq L] [DecidableEq R]
  {eg : Engine b A.q.graph} {ps : List Stack.Exchange}

theorem shape (hc : A.Commit A' cap es) (hr : 0 < r) (cur : A.q.Cursor lo)
    (g : Stage.Feed A lo eg s base keys p k)
    (parse : Stack.exchanges (answer (A.liveEntry lo).tape) = some ps) :
    Emit.queue p r A.q.labels.length + 4*(A.q.stream₀ ps).length < 2^b ∧
    Stage.Receipt.left (A,cap,es) = A.q.stream₀ ps ∧
    Stage.Receipt.right (A,cap,es) = A.q.stream₁ ps := by
  have full : Stack.exchanges es = some ps := by
    rw [(A.live_total hr cur hc.1).2.2,Stack.exchanges,Frozen.dark_read]
    exact parse
  have any : es.any (fun e => cost e == .win) = true := by simpa using hc.2.1
  refine ⟨?_,by simp [Stage.Receipt.left,any,full],by simp [Stage.Receipt.right,any,full]⟩
  obtain ⟨ys,old,wide,_⟩ := hc.width hr
  have hh := Option.some.inj (old.symm.trans full)
  subst ys
  obtain ⟨_,_,_,_,inp,_⟩ := g.events
  have hist := Parser.read_exchanges parse
  obtain ⟨_,_,_,_,out,_⟩ := Parser.execution inp (by rw [hist];simp)
  rw [hist] at out
  have depth : (Stack.back ps.reverse).length ≤ (answer (A.liveEntry lo).tape).length := out.2.2.1
  exact lt_of_le_of_lt (Nat.add_le_add_left (by omega : 4*(A.q.stream₀ ps).length ≤
      (answer (A.liveEntry lo).tape).length) _) inp.high

theorem Aligned.updated (C : Aligned π σ τ B A) (hc : A.Commit A' cap es)
    (moves : Replay P σ τ B (A.q.stream₀ ps) (A.q.stream₁ ps) T k)
    (lhs : A'.q.v₀ = A.q.v₀.applyLeft (A.q.stream₀ ps))
    (rhs : A'.q.v₁ = A.q.v₁.applyRight (A.q.stream₁ ps)) :
    Aligned π σ τ T A' := by
  obtain ⟨hl,hr⟩ := moves.layouts C.left C.right
  exact ⟨by rw [hc.same_tags];exact C.tags,lhs.symm ▸ hl,rhs.symm ▸ hr⟩

def Engines.driver (P : Engines e η g h) (c : Cmd) :=
  Cmd.seq (Emit.driver c) (.branch 170 .skip P.play)

omit [DecidableEq F] in
theorem tape_saved {a : ℕ} (M : Saved P s t r n)
    (low : P.stop r n ≤ a) (hi : a+2*es.length < 2^b)
    (Z : Parser.Tape s a es) : Parser.Tape t a es := by
  induction es generalizing a with
  | nil => exact True.intro
  | cons y ys ih =>
    rw [List.length_cons] at hi
    refine ⟨?_,?_,ih (by omega) (by omega) Z.2.2⟩
    · rw [M _ (Or.inr (Or.inr (by rw [word_exact (by omega)];exact low)))]
      exact Z.1
    · rw [M _ (Or.inr (Or.inr (by rw [word_exact (by omega)];omega)))]
      exact Z.2.1

/- The probe includes both the search (on the supplied live callback
image) and the queue consumer. The successful branch returns the same
numbered GX successor matrices, not a fresh algorithmic witness. -/
set_option maxHeartbeats 1500000 in
theorem commit (H : Present e B s hb g h) (width : P.Fits n b)
    (sl : B.slack) (C : Aligned π σ τ B A)
    (hc : A.Commit A' cap es) (cur : A.q.Cursor lo)
    (feed : Stage.Feed A lo eg s base keys p k)
    (sep : P.stop r n ≤ eg.first)
    (text : (producer eg.code).span < 2^b)
    (left : s.reg 178 = word b (SlotsInit.inv false r n))
    (right : s.reg 179 = word b (SlotsInit.inv true r n)) :
    ∃ T t cpu moves, Exec (P.driver eg.code) s (cpu+(1+moves)) t ∧
      cpu+1 ≤ Stage.probeCost A lo k eg.fees ∧
      Replay P σ τ B (Stage.Receipt.left (A,cap,es)) (Stage.Receipt.right (A,cap,es)) T moves ∧
      Present e T t hb g h ∧ T.slack ∧ Aligned π σ τ T A' ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) (answer (A.liveEntry lo).tape) ∧
      t.reg 170 = word b 0 ∧
      (t.reg 141).val = A.q.nextCursor lo (answer (A.liveEntry lo).tape) ∧
      lo < (t.reg 141).val ∧ (t.reg 141).val ≤ r ∧ A'.q.Cursor (t.reg 141).val ∧
      (∀ x, quantity x (A.liveEntry lo).tape + A'.potential (t.reg 141).val x ≤ A.potential lo x) ∧
      Lower s t r n ∧
      (∀ a : Word b, P.stop r n ≤ a.val → a.val < eg.first → t.mem a = s.mem a) := by
  have hr := H.space.pos
  have L₀ := H.bank sep C.left C.tags
  have R₀ := H.bank sep C.right C.tags
  obtain ⟨_,v,cpu,ps,_,_,parse,_,run,hcpu,fr,tape,flag,count,Q,_,cursor,old,new,next,
    pay,hl,hr'⟩ := hc.drive hr cur feed left right L₀ R₀
  have V := H.saved (P:=P) (t:=v) (fun z hz => fr z (hz.trans_le sep))
  obtain ⟨bound,fst,snd⟩ := shape hc hr cur feed parse
  obtain ⟨ptr,pl,pr,rows⟩ := feed.driver_ports text run
  have G : Band P b r n (Emit.queue p r A.q.labels.length) (4*(A.q.stream₀ ps).length) :=
    ⟨sep.trans feed.cut.1,bound⟩
  have K : Pins v r n (Emit.queue p r A.q.labels.length) (4*(A.q.stream₀ ps).length) :=
    ⟨rows,ptr,by rw [←count,word_round],pl.trans left,pr.trans right⟩
  obtain ⟨t,T,moves,he,T₁,T₂,rep,sa,_,keep⟩ := V.play width sl K G Q
  have nextC := C.updated hc rep hl hr'
  refine ⟨T,t,cpu,moves,.seq run (.no flag he),hcpu,by rw [fst,snd];exact rep,
    T₁,T₂,nextC,?_,keep.2.trans flag,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,inp,_⟩ := feed.events
    have low : eg.first ≤ Emit.tape p r A.q.labels.length :=
      (eg.split.trans feed.arena).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact tape_saved sa (sep.trans low) (inp.low.trans_lt ((Nat.le_add_right _ _).trans_lt inp.high)) tape
  · rw [keep.1];exact cursor
  · rw [keep.1];exact old
  · rw [keep.1];exact new
  · rw [keep.1];exact next
  · rw [keep.1];exact pay
  · intro i hi
    have lt : i.val < eg.first := hi.trans_le
      ((Nat.le_add_right _ _).trans ((P.arrays H.space).trans sep))
    exact (sa i (.inl hi)).trans (fr i lt)
  · exact fun a low hi => (sa a (Or.inr (Or.inr low))).trans (fr a hi)

/- The miss branch returns the same numerical banks. Pricing and resetting
the recursive search after the miss are separate caller obligations. -/
omit [DecidableEq L] [DecidableEq R] in
theorem restart [Fintype E] (H : Present e B s hb g h)
    (C : Aligned π σ τ B A)
    (hc : A.Restart A' cap es) (cur : A.q.Cursor lo)
    (feed : Stage.Feed A lo eg s base keys p k)
    (sep : P.stop r n ≤ eg.first) :
    ∃ t cpu, Exec (P.driver eg.code) s (cpu+(1+0+1)) t ∧
      cpu+1 ≤ Stage.probeCost A lo k eg.fees ∧
      Present e B t hb g h ∧ Aligned π σ τ B A' ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) (answer (A.liveEntry lo).tape) ∧
      t.reg 170 = word b 1 ∧ t.reg 141 = word b 0 ∧ A'.q.Cursor (t.reg 141).val ∧
      (∀ i : Word b, i.val < eg.first → t.mem i=s.mem i) := by
  have hr := H.space.pos
  obtain ⟨_,v,cpu,run,hcpu,fr,tape,flag,cursor,next⟩ := hc.drive hr cur feed
  have nz : v.reg 170 ≠ word b 0 := by
    rw [flag]
    have := feed.width
    exact wNonzero (by omega) (by decide)
  have V := H.saved (P:=P) (t:=v) (fun z hz => fr z (hz.trans_le sep))
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_,_,hl,hr',_⟩ := hc
  refine ⟨v,cpu,.seq run (.yes nz .skip),hcpu,V,⟨?_,?_,?_⟩,tape,flag,cursor,next,fr⟩
  · rw [hp];exact C.tags
  · rw [hl];exact C.left
  · rw [hr'];exact C.right

end WMI.PivotCache.Twin
