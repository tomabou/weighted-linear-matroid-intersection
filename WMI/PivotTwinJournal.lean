import WMI.PivotTwinCounter

/-!
# Preserving the event cursor through actual numerical replay

The stack parser destroys its input counter and the numerical engine
may overwrite its registers. The three words just after the parked
digit record the producer's clock, tape address and count. All other
memory is unchanged. The parser's bank pointers are recomputed from
the original header, so a support subroutine need not preserve them.
-/
namespace WMI.PivotCache.Twin.Journal
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
variable {F : Type} [Field F] {b q r n g h lo k u p d cap base keys top endAt : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B T : Book F r n} {P : Engines e η g h}
  {L R E : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {A A' : Stage c L R}
  {es : List Event}

def store : List Op :=
  [.alu .add 142 142 144,.store 142 160,
   .alu .add 142 142 144,.store 142 162,
   .alu .add 142 142 144,.store 142 164]

def capture (P : Engines e η g h) : Cmd := .seq (Twin.prepare P.reserve) (block store)

structure Kept (s : State b) (addr p top : ℕ) (es : List Event) : Prop where
  clock : s.mem (word b (addr+1)) = word b top
  loc : s.mem (word b (addr+2)) = word b p
  count : s.mem (word b (addr+3)) = word b es.length
  tape : Parser.Tape s p es
  low : addr + 4 ≤ p
  high : p+2*es.length < 2^b

theorem agree (H : Parser.Tape s p es) (high : p+2*es.length<2^b)
    (fr : ∀ z : Word b, p≤z.val → z.val<p+2*es.length → t.mem z=s.mem z) : Parser.Tape t p es := by
  induction es generalizing p with
  | nil => trivial
  | cons e es ih =>
    rw [List.length_cons] at fr high
    have addr (x : ℕ) (h : p≤x) (l : x≤p+1) : t.mem (word b x)=s.mem (word b x) :=
      fr _ (by rw [word_exact (by omega)];exact h) (by rw [word_exact (by omega)];omega)
    exact ⟨(addr _ le_rfl (by omega)).trans H.1,(addr _ (by omega) le_rfl).trans H.2.1,
      ih H.2.2 (by omega) (fun z hz lt => fr _ (by omega) (by omega))⟩

theorem Kept.frame (H : Kept s base p top es)
    (fr : ∀ z : Word b, base<z.val → z.val<p+2*es.length → t.mem z=s.mem z) :
    Kept t base p top es := by
  have := H.high
  have := H.low
  have adr (j : ℕ) (hj : base<j) (hi : j<p) : t.mem (word b j) = s.mem (word b j) :=
    fr _ (by rw [word_exact (by omega)];exact hj) (by rw [word_exact (by omega)];omega)
  exact ⟨(adr _ (by omega) (by omega)).trans H.clock,
    (adr _ (by omega) (by omega)).trans H.loc,
    (adr _ (by omega) (by omega)).trans H.count,
    agree H.tape H.high (fun z hz l => fr _ (by omega) l),H.low,H.high⟩

private theorem block_val {xs : List Op} (h : Exec (block xs) s k t) : t = execute xs s := by
  induction xs generalizing s k with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases h with
    | seq first rest => cases first;exact ih rest

private theorem pins {j : ℕ} (run : Exec (prepare j) s k t) (hd : Header s n)
    (i : Reg) (hi : i=160 ∨ i=162 ∨ i=163 ∨ i=164) : t.reg i=s.reg i := by
  cases run with
  | seq a z =>
    cases z with
    | seq m c =>
      obtain rfl := block_val a
      obtain rfl := block_val m
      obtain rfl := block_val c
      have := (position_exec j (s:=execute SeedRAM.ColdStart.position s) (N:=n) hd).2.2
      rcases hi with rfl|rfl|rfl|rfl
      all_goals exact this _ (by decide) (by decide) (by decide) (by decide)

private theorem moved (H : Parser.Input s p u es) (clk : (s.reg 160).val=top)
    (args : SeedRAM.Args s (job r n d)) (gap : ptr d n+4≤p) :
    let t := execute store s
    Kept t (ptr d n) p top es ∧ Parser.Input t p u es ∧
    (∀ z : Word b, z.val ≤ ptr d n ∨ ptr d n+4 ≤ z.val → t.mem z=s.mem z) := by
  intro t
  let addr := ptr d n
  have hi := H.high
  have lo := H.low
  change addr+4≤p at gap
  have c1 : Bin.eval .add (s.reg 142) (s.reg 144) = word b (addr+1) := by
    rw [args.dest,args.top,wAdd]
  have c2 : Bin.eval .add (word b (addr+1)) (s.reg 144) = word b (addr+2) := by
    rw [args.top,wAdd];rfl
  have c3 : Bin.eval .add (word b (addr+2)) (s.reg 144) = word b (addr+3) := by
    rw [args.top,wAdd];rfl
  have eq : t.mem = (((s.write (word b (addr+1)) (word b top)).write
      (word b (addr+2)) (word b p)).write (word b (addr+3)) (word b es.length)).mem := by
    let x := Bin.eval .add (s.reg 142) (s.reg 144)
    let y := Bin.eval .add x (s.reg 144)
    change (((s.write x (s.reg 160)).write y (s.reg 162)).write
      (Bin.eval .add y (s.reg 144)) (s.reg 164)).mem = _
    unfold y x
    rw [c1,c2,c3,H.ptr,H.todo,←clk,word_round]
  have outside (z : Word b) (hz : z.val ≤ addr ∨ addr+4 ≤ z.val) : t.mem z=s.mem z := by
    have away (j : ℕ) (hj : addr<j) (hk : j<addr+4) : z ≠ word b j := by
      intro eq
      have val := congrArg Fin.val eq
      rw [word_exact (by omega)] at val
      omega
    rw [eq,State.write_ne _ _ (away _ (by omega) (by omega)),
      State.write_ne _ _ (away _ (by omega) (by omega)),
      State.write_ne _ _ (away _ (by omega) (by omega))]
  have feed := agree (t:=t) H.tape (by omega) (fun z hz _ => outside z (by omega))
  refine ⟨⟨?_,?_,?_,feed,gap,by omega⟩,⟨feed,H.ptr,H.base,H.todo,lo,hi,H.width⟩,outside⟩
  all_goals
    have ne (x y : ℕ) (xy : x<y) (hy : y≤addr+3) : word b x ≠ word b y := by
      intro q
      have v := congrArg Fin.val q
      rw [word_exact (by omega),word_exact (by omega)] at v
      omega
    change t.mem (word b (addr+_)) = _
    rw [eq]
  · rw [State.write_ne _ _ (ne _ _ (by omega) (by omega)),
      State.write_ne _ _ (ne _ _ (by omega) (by omega)),State.write_eq]
  · rw [State.write_ne _ _ (ne _ _ (by omega) (by omega)),State.write_eq]
  · rw [State.write_eq]

theorem capture_raw (row : s.mem (word b 0)=word b r)
    (col : s.mem (word b 1)=word b n)
    (inp : Parser.Input s p u es) (clk : (s.reg 160).val=top) (gap : P.cell n+4≤p) :
    ∃ t, Exec (capture P) s (P.reserve+47) t ∧
      Kept t (P.cell n) p top es ∧ Parser.Input t p u es ∧
      (∀ z : Word b, z.val ≤ P.cell n ∨ P.cell n+4 ≤ z.val → t.mem z=s.mem z) ∧
      t.reg 100 = word b (SlotsInit.index false r n) ∧ t.reg 102 = word b r ∧
      t.reg 178 = word b (SlotsInit.inv false r n) ∧
      t.reg 179 = word b (SlotsInit.inv true r n) := by
  obtain ⟨w,he,mem,args,left,right⟩ := header_hooks row col P.reserve
  have hs := pins he col
  have inp' : Parser.Input w p u es := by
    refine ⟨agree inp.tape (inp.low.trans_lt ((Nat.le_add_right _ _).trans_lt inp.high))
        (fun z _ _ => congrFun mem z),
      (hs 162 (by simp)).trans inp.ptr,(hs 163 (by simp)).trans inp.base,
      (hs 164 (by simp)).trans inp.todo,inp.low,inp.high,inp.width⟩
  obtain ⟨K,I,fr⟩ := moved inp' (top:=top) (by rw [hs 160 (by simp),clk]) args gap
  have run := Exec.seq he (block_exec store w)
  exact ⟨_,run,K,I,
    fun z hz => (fr z hz).trans (congrFun mem z),args.labels,args.rows,left,right⟩

theorem capture_exec (H : Present e B s hb g h)
    (inp : Parser.Input s p u es) (clk : (s.reg 160).val=top) (gap : P.cell n+4≤p) :
    ∃ t, Exec (capture P) s (P.reserve+47) t ∧
      Kept t (P.cell n) p top es ∧ Parser.Input t p u es ∧
      (∀ z : Word b, z.val ≤ P.cell n ∨ P.cell n+4 ≤ z.val → t.mem z=s.mem z) ∧
      t.reg 100 = word b (SlotsInit.index false r n) ∧ t.reg 102 = word b r ∧
      t.reg 178 = word b (SlotsInit.inv false r n) ∧
      t.reg 179 = word b (SlotsInit.inv true r n) :=
  capture_raw H.rows H.cols inp clk gap

variable [DecidableEq E] [DecidableEq F]

/-- A producer only needs to preserve the designated low regions and
return a located, counted tape with the exact shifted clock. There is
no condition on its remaining register file. -/
structure Delivery {n : ℕ} (P : Engines e η g h) (probe : Cmd) (s : State b)
    (A : Stage c L R) where
  lo : ℕ
  first : ℕ
  tape : ℕ
  queue : ℕ
  budget : ℕ
  cur : A.q.Cursor lo
  room : P.cell n+4 ≤ first
  start : first ≤ tape
  run : ∃ v k, Exec probe s k v ∧ k ≤ budget ∧
    Parser.Input v tape queue (answer (A.liveEntry lo).tape) ∧
    (v.reg 160).val=A.q.liveTop lo ∧
    ∀ x : Word b, x.val < first → v.mem x = s.mem x

variable {probe : Cmd}

/-- `n` counts original columns, while the permanent inventory used in
the producer may also contain dummies. -/
def Retained (P : Engines e η g h) (s t : State b) (r n first : ℕ) :=
    Lower s t r n ∧ ∀ z : Word b, P.stop r n ≤ z.val → z.val < first →
      z.val ≤ P.cell n ∨ P.cell n + 4 ≤ z.val → t.mem z=s.mem z

def Ticket (D : Delivery (n:=n) P probe s A) (t : State b) :=
  Kept t (P.cell n) D.tape (A.q.liveTop D.lo) (answer (A.liveEntry D.lo).tape)

def Delivery.read (D : Delivery (n:=n) P probe s A) :=
  D.budget + P.reserve + 63 + 24*(answer (A.liveEntry D.lo).tape).length

theorem Delivery.bounds (D : Delivery (n:=n) P probe s A) :
    D.first ≤ D.queue ∧ D.queue + (answer (A.liveEntry D.lo).tape).length < 2^b := by
  obtain ⟨_,_,_,_,inp,_⟩ := D.run
  exact ⟨D.start.trans ((Nat.le_add_right _ _).trans inp.low),inp.high⟩

theorem Delivery.rawStage (row : s.mem (word b 0)=word b r)
    (col : s.mem (word b 1)=word b n) (D : Delivery (n:=n) P probe s A) :
    ∃ v k, Exec (.seq probe (capture P)) s k v ∧ k ≤ D.budget + P.reserve + 47 ∧
      Ticket D v ∧ Parser.Input v D.tape D.queue (answer (A.liveEntry D.lo).tape) ∧
      (∀ x : Word b, x.val < D.first → x.val ≤ P.cell n ∨ P.cell n+4 ≤ x.val →
        v.mem x=s.mem x) ∧
      v.reg 100=word b (SlotsInit.index false r n) ∧ v.reg 102=word b r ∧
      v.reg 178=word b (SlotsInit.inv false r n) ∧ v.reg 179=word b (SlotsInit.inv true r n) := by
  obtain ⟨u,k,run,time,inp,clk,fr⟩ := D.run
  have gap := D.room
  have room := D.bounds
  have h₀ := (fr (word b 0) (by rw [word_exact (by omega)];omega)).trans row
  have h₁ := (fr (word b 1) (by rw [word_exact (by omega)];omega)).trans col
  obtain ⟨v,he,tick,valid,keep,rest⟩ := capture_raw h₀ h₁ inp clk (D.room.trans D.start)
  exact ⟨v,_,.seq run he,by omega,tick,valid,
    fun x hx h => (keep x h).trans (fr x hx),rest⟩

theorem Delivery.stage (H : Present e B s hb g h) (D : Delivery (n:=n) P probe s A) :
    ∃ v k, Exec (.seq probe (capture P)) s k v ∧ k ≤ D.budget + P.reserve + 47 ∧
      Ticket D v ∧ Parser.Input v D.tape D.queue (answer (A.liveEntry D.lo).tape) ∧
      (∀ x : Word b, x.val < D.first → x.val ≤ P.cell n ∨ P.cell n+4 ≤ x.val →
        v.mem x=s.mem x) ∧
      v.reg 100=word b (SlotsInit.index false r n) ∧ v.reg 102=word b r ∧
      v.reg 178=word b (SlotsInit.inv false r n) ∧ v.reg 179=word b (SlotsInit.inv true r n) :=
  D.rawStage H.rows H.cols

variable {eg : Emit.Engine b A.q.graph}

def online (cur : A.q.Cursor lo) (g : Stage.Feed A lo eg s base keys p k)
    (sep : P.cell n+4 ≤ eg.first) : Delivery (n:=n) P (Emit.producer eg.code) s A where
  lo := lo
  first := eg.first
  tape := Emit.tape p r A.q.labels.length
  queue := Emit.queue p r A.q.labels.length
  budget := 22*(r-lo)+34+k+eg.fees.cost (answer (A.liveEntry lo).tape)
  cur := cur
  room := sep
  start := (eg.split.trans g.arena).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  run := by
    obtain ⟨v,k,hk,hcost,inp,_,_,_,_,clk,fr⟩ := g.events
    exact ⟨v,k,hk,hcost,inp,clk,fr⟩

end WMI.PivotCache.Twin.Journal
