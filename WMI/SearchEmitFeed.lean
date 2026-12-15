import WMI.SearchEmitMachine

/-!
# A single producer command from the frozen basis

The program gathers only the active suffix, computes all three arena
boundaries from r and the current ground-set width, then writes records
from local child probes. It does not receive a seed tape, a callback
schedule, or an event stream. The cumulative potential is charged
separately from the exact two orientation counts.
-/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM WMI.GX.Net.Priority

def scratch (p r : ℕ) := p+3*r
def tape (p r n : ℕ) := scratch p r + 2*Stage.eventMax r n
def queue (p r n : ℕ) := tape p r n + 2*Stage.eventMax r n

def position : List Op :=
  [.lit 161 3,.alu .mul 161 161 102,.alu .add 161 142 161,
   .lit 162 10,.alu .mul 162 162 102,.lit 163 6,.alu .mul 163 163 140,
   .alu .add 163 162 163,.alu .add 163 163 163,.alu .add 162 161 163,.alu .add 163 162 163]
def producer (engine : Cmd) := Cmd.seq SeedRAM.code (.seq (block position) (code engine))
def driver (engine : Cmd) := Cmd.seq (producer engine) Parser.command

variable {b p r n : ℕ} {s : State b}

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.mul_mod]

theorem allocated (h : s.reg 142 = word b p) (hr : s.reg 102 = word b r)
    (hn : s.reg 140 = word b n) :
    let t := execute position s
    t.reg 161 = word b (scratch p r) ∧ t.reg 162 = word b (tape p r n) ∧
    t.reg 163 = word b (queue p r n) := by
  intro t
  have z : t.reg 161 = word b (scratch p r) := by
    change Bin.eval .add (s.reg 142) (Bin.eval .mul (word b 3) (s.reg 102)) = _
    rw [h,hr,mul,Parser.add];rfl
  let capacity := Bin.eval .add (Bin.eval .mul (word b 10) (s.reg 102))
    (Bin.eval .mul (word b 6) (s.reg 140))
  have cap : Bin.eval .add capacity capacity = word b (2*Stage.eventMax r n) := by
    unfold capacity
    rw [hr,hn,mul,mul,Parser.add,Parser.add,two_mul];rfl
  have d : t.reg 162 = word b (tape p r n) := by
    change Bin.eval .add (t.reg 161) (Bin.eval .add capacity capacity) = _
    rw [z,cap,Parser.add]; rfl
  refine ⟨z,d,?_⟩
  change Bin.eval .add (t.reg 162) (Bin.eval .add capacity capacity) = _
  rw [d,cap,Parser.add];rfl

end WMI.Search.Emit

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Emit WMI.RAM

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : Stage c F₀ F₁} {lo b k base keys p : ℕ} {s : State b}

structure Feed (A : Stage c F₀ F₁) (lo : ℕ) (eg : Engine b A.q.graph) (s : State b)
    (base keys p k : ℕ) : Prop where
  fit : SeedRAM.Fit b (A.seedJob base keys p lo)
  tags : A.NormalTags
  clock : 2*A.q.top+1 < 2^b
  args : SeedRAM.Args s (A.seedJob base keys p lo)
  resident : Resident s A base keys lo
  width : 11 < 2^b
  arena : eg.lo ≤ p
  high : Emit.queue p r A.q.labels.length + eventMax r A.q.labels.length < 2^b
  engine : eg.hold s.mem ([],[]) k
  roots : ∀ i j : Fin r, lo ≤ i.val → A.state.b₀ i = .inr j → eg.ok (.source false (A.p.tag (.inr j)))

variable {eg : Engine b A.q.graph}

theorem Feed.events (h : Feed A lo eg s base keys p k) :
    let e := A.liveEntry lo
    let n := A.q.labels.length
    ∃ t clocks, Exec (producer eg.code) s clocks t ∧
      clocks ≤ 22*(r-lo)+34+k+eg.fees.cost (answer e.tape) ∧
      Parser.Input t (Emit.tape p r n) (Emit.queue p r n) (answer e.tape) ∧
      t.reg 100 = word b base ∧ t.reg 102 = word b r ∧
      t.reg 178 = s.reg 178 ∧ t.reg 179 = s.reg 179 ∧
      (t.reg 160).val = A.q.liveTop lo ∧
      (∀ i : Word b, i.val < eg.first → t.mem i=s.mem i) := by
  intro e n
  obtain ⟨v,q,run,hq,data,top⟩ := seed_execution h.fit h.tags h.clock h.args h.resident
  have dest : v.reg 142 = word b p := (data.preserved _ (by decide)).trans h.args.dest
  have rows : v.reg 102 = word b r := (data.preserved _ (by decide)).trans h.args.rows
  have limit : v.reg 140 = word b n := (data.preserved _ (by decide)).trans h.args.limit
  obtain ⟨hz,hd,hu⟩ := allocated dest rows limit
  let w := execute position v
  have high : Emit.queue p r n + eventMax r n < 2^b := h.high
  have stack : scratch p r+2*eventMax r n ≤ Emit.tape p r n := le_rfl
  have sep : Emit.tape p r n+2*eventMax r n ≤ Emit.queue p r n := le_rfl
  have seedSpace : p+3*e.seeds.length ≤ scratch p r := by
    have hlen : e.seeds.length ≤ r-lo := A.q.active_bound lo
    unfold scratch;omega
  have fr (z : Word b) (hz : z.val < eg.lo) : w.mem z = s.mem z :=
    data.frame _ (.inl (hz.trans_le h.arena))
  have first (a : Seed) (ha : a ∈ e.seeds) : ∃ i j : Fin r, lo ≤ i.val ∧
      A.state.b₀ i = .inr j ∧ a = (i.val,A.q.graph.part (.source false (A.p.tag (.inr j)))) := by
    change a ∈ A.q.active lo at ha
    rw [A.q.active_live] at ha
    exact A.q.live_iff.mp ha
  have shape (a : Seed) (ha : a ∈ e.seeds) : ∃ v, a.2 = A.q.graph.part v := by
    obtain ⟨_,_,_,_,rfl⟩ := first a ha
    exact ⟨_,rfl⟩
  have roots : Stack.LeftRoots e.seeds := by
    intro serial v hv
    obtain ⟨_,_,_,_,he⟩ := first _ hv
    rw [(Prod.mk.inj he).2]
    exact ⟨_,forgot _ _⟩
  have present (a : Seed) (ha : a ∈ e.seeds) : eg.ok (Stack.forget a.2) := by
    obtain ⟨i,j,le,hi,rfl⟩ := first a ha
    simp only [forgot];exact h.roots _ _ le hi
  have start : Start eg w p (scratch p r) (Emit.tape p r n) (Emit.queue p r n) (eventMax r n) k
      e.seeds :=
    ⟨⟨h.width,stack,by omega⟩,h.arena,seedSpace,sep,high,
     Seeds.frame data.records (u:=0) (Nat.zero_le _) (by omega) (fun _ _ => rfl),
     dest,data.count,hz,hd,hu,eg.stable fr h.engine,present⟩
  have hc : A.q.graph.cols.length ≤ n+r := by
    change (A.p.columns A.state A.q.labels).length ≤ A.q.labels.length+r
    unfold columns
    rw [(List.mergeSort_perm _ _).length_eq]
    exact (List.dedup_sublist _).length_le.trans (by simp)
  have size : 4*e.seeds.length+6*A.q.graph.cols.length ≤ eventMax r n := by
    have hlen : e.seeds.length ≤ r-lo := A.q.active_bound lo
    unfold eventMax;omega
  obtain ⟨t,n',he,bound,input,regs,mem⟩ := emit start
    (split_order A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut) shape roots size
  change n' ≤ 12+k+eg.fees.cost (answer e.tape) at bound
  refine ⟨t,_,.seq run (.seq (block_exec _ _) he),?_,input,?_,?_,?_,?_,?_,?_⟩
  · rw [show position.length=11 from rfl];omega
  · exact (regs 100 (by decide) (by decide)).trans ((data.preserved _ (by decide)).trans h.args.labels)
  · exact (regs 102 (by decide) (by decide)).trans rows
  · exact (regs 178 (by decide) (by decide)).trans (data.preserved _ (by decide))
  · exact (regs 179 (by decide) (by decide)).trans (data.preserved _ (by decide))
  · rw [regs 160 (by decide) (by decide)];exact top
  · exact fun j hj => (mem _ hj).trans (fr _ (hj.trans_le eg.split))

end WMI.GX.Net.Priority.Stage

