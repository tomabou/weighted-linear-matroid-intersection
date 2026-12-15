import WMI.SearchPriceModeInput
import WMI.PivotSeed

/-! Runtime initialization of the exact predecessor-sweep pointers.
They are inferred from the preserved archive header and the physical
beginAt address of the current cap. No ready-mode advice is read. -/
namespace WMI.Search.Build.ModeInput
open WMI.RAM WMI.GX WMI.GX.Net WMI.Search.LeafCursor
open WMI.Packed.Rows WMI.Packed.Walk
open WMI.PivotCache.Seed
variable {b r n lo arc e q : ℕ} {s t : State b}

def setup : List Op :=
  [.lit 66 1,.load 69 165,.alu .add 70 165 66,.load 70 70,
   .alu .add 71 69 70,.alu .add 61 71 71,.mov 62 225,
   .lit 72 8,.alu .mul 60 72 71,.alu .add 60 220 60,
   .lit 72 28,.alu .mul 63 72 71,.alu .add 63 220 63,
   .lit 72 30,.alu .mul 64 72 71,.alu .add 64 220 64,
   .lit 72 62,.alu .mul 65 72 71,.alu .add 65 220 65,
   .lit 67 4,.lit 68 32,.mov 53 220,.mov 54 52,.lit 55 0,.lit 51 1,.lit 52 2]

def run := Cmd.seq (block setup) Native.scan

structure Setup (s : State b) (lo arc r n e q : ℕ) : Prop where
  low : s.reg 220=word b lo
  archive : s.reg 165=word b arc
  rankWord : s.mem (word b arc)=word b r
  sizeWord : s.mem (word b (arc+1))=word b (n+r)
  keys : s.reg 225=word b e
  count : s.reg 52=word b q

set_option linter.unusedSimpArgs false in
theorem setup_exec (H : Setup s lo arc r n e q) {ds : List ℕ} (len : ds.length=q) :
    let t := execute setup s
    let C := WMI.PivotCache.Seed.cols r n
    Native.Stream t (lo+8*C) (2*C) e (lo+30*C) (lo+62*C) (lo+28*C) ∧
      Native.Round t lo ds 0 ∧ t.mem=s.mem := by
  intro t C
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals
    simp (config:={maxSteps:=60000}) [t,setup,Op.exec,H.low,H.archive,H.rankWord,H.sizeWord,H.keys,H.count,
      C,wAdd,wMul,←two_mul,len]

def keep (i : Reg) := i=90 ∨ i=91 ∨ i=141 ∨ i=163 ∨ i=165 ∨ i=170 ∨ i=178 ∨ i=179 ∨ i=220 ∨ i=225

theorem keep_run {tick : ℕ} (h : Exec run s tick t) (i : Reg) (hi : keep i) :
    t.reg i=s.reg i := by
  apply saved h
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide


open WMI.GX.Net.Physical.Book.Link
variable {E K F₀ F₁ : Type} [Field K] [DecidableEq E]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Priority.Stage c F₀ F₁} {G : Grid b} {a d mate : ℕ}
variable {ds : List ℕ} {pts : List Native.Point}

theorem Ready.setup_run
    (H : Ready A s (lo+8*cols r n) a (lo+28*cols r n) pts)
    (args : Setup s lo arc r n (a+1) ds.length)
    (count : pts.length=2*cols r n)
    (shape : G.atoms=lo+30*cols r n ∧ G.ranks=lo+62*cols r n)
    (T : Tape s lo ds)
    (R : Native.Space b (lo+8*cols r n) (a+1) (lo+28*cols r n) G.atoms G.ranks lo G.n pts ds)
    (ordered : ds.Pairwise (·≤·)) (tags : ∀ z, A.p.tag z<G.n)
    (small : 2*A.q.top+1<2^b) (ranks : G.ranks+32*G.n≤d) (modes : G.atoms+32*G.n≤d) :
    ∃ t tick, Exec run s tick t ∧ tick≤setup.length+1+76*pts.length+9*ds.length ∧
      ModeImage G t d A ds pts ∧ Native.FinalFrame s t G.atoms G.ranks pts ∧
      ∀ i : Reg, keep i → t.reg i=s.reg i := by
  let t := execute setup s
  obtain ⟨S,B,F⟩ := setup_exec args (ds:=ds) rfl
  have base : Ready A t (lo+8*cols r n) a (lo+28*cols r n) pts := by
    refine ⟨?_,H.sorted,H.unique,H.coverage,H.source⟩
    intro j
    have C := H.input j
    exact ⟨(congrFun F _).trans C.idx,(congrFun F _).trans C.tier,
      (congrFun F _).trans C.opposite,(congrFun F _).trans C.mate⟩
  rw [←count,←shape.1,←shape.2] at S
  have tape : Tape t lo ds := by
    intro j
    have U := T j
    exact ⟨U.1,(congrFun F _).trans U.2⟩
  obtain ⟨v,k,E,vk,image,fr⟩ := base.modeImage S B tape R ordered tags small ranks modes
  have path : Exec run s (setup.length+k) v := .seq (block_exec setup s) E
  refine ⟨_,_,path,by omega,image,?_,keep_run path⟩
  intro a ha
  exact (fr a ha).trans (congrFun F a)


theorem cuts_tape {q w top : ℕ} (I : Cuts.Image s lo q w ds) (B : Breaks G ds top)
    (h : top<2^b) : Tape s lo ds := by
  intro j
  exact ⟨(B.ceiling _ (List.getElem_mem j.isLt)).trans_lt h,(I.index j.val j.isLt).1⟩

theorem mate_reads_of_graph [DecidableEq K]
    (memory : ∀ (i : Bool) z, s.mem (word b (mate+(2*A.p.tag z+i.toNat)))=
      word b ((A.q.graph.mate i (A.p.tag z)).toNat)) :
    MateReads s A mate := by
  intro i z
  rw [←gate_exact A i z]
  exact memory i z

set_option linter.unusedSimpArgs false in
theorem Ready.room
    (H : Ready A s (lo+8*cols r n) a (lo+28*cols r n) pts)
    (count : pts.length=2*cols r n) (cutCount : ds.length=Cuts.total r)
    (size : G.n=cols r n)
    (shape : G.atoms=lo+30*cols r n ∧ G.ranks=lo+62*cols r n)
    (keys : a+1+8*cols r n≤lo+30*cols r n)
    (width : 1<b) (hr : 0<r) (lim : lo+94*cols r n<2^b)
    (tags : ∀ z, A.p.tag z<G.n) (small : 2*A.q.top+1<2^b) :
    Native.Space b (lo+8*cols r n) (a+1) (lo+28*cols r n) G.atoms G.ranks lo G.n pts ds := by
  have D := Cuts.small hr
  refine ⟨width,?_,?_,?_,?_,?_,?_,H.pointsFit tags small,?_,?_⟩
  all_goals (try simp only [size,shape.1,shape.2]); unfold WMI.PivotCache.Seed.cols at *; omega

end WMI.Search.Build.ModeInput
