import WMI.SearchCSRProbe

/-!
# Uniform support callback on resident rows

There is a single piece of code. Even the position of the descriptor
arena comes from two input cells. Each marked source funds at most one
pass over its own row. The theorem below is an iterator result, not
a bound for creating or refreshing the input rows.
-/
namespace WMI.Search.Emit.CSR
open Cut Cut.Frozen Stack WMI.RAM

variable {b r n p k a : ℕ} {f : Frozen} {v w : Node} {m : Marks} {s t : State b}
variable {x y : Word b → Word b} {xs ys : Seen} {R : Node → Seen}
variable {C : Chart b f}

def reply : List Op :=
  [.lit 34 2,.lit 35 1,.alu .add 34 30 34,.load 27 34,
   .alu .add 34 34 35,.load 28 34,.alu .add 34 34 35,.load 29 34,.store 30 35]
def report : Cmd := .branch 30 (block reply) (.op (.lit 27 0))
def code : Cmd := .seq position (.seq pick report)

private theorem not_pinned (i : Reg) (pin : Pinned i) (d : Reg)
    (lo : 22 < d.val) (hi : d.val < 100) : i ≠ d := by
  unfold Pinned at pin
  rintro rfl;omega

theorem preserves (run : Exec code s k t) (i : Reg) (pin : Pinned i) :
    t.reg i = s.reg i := by
  apply PivotCache.Move.Preserves.value run
  simp only [code,position,location,pick,root,top,beginRow,scan,inspect,advance,
    report,reply,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact not_pinned i pin _ (by decide) (by decide)

theorem pos_preserves (run : Exec position s k t) : t.reg 22 = s.reg 22 := by
  apply PivotCache.Move.Preserves.value run
  simp only [position,location,block,PivotCache.Move.Preserves]
  decide

theorem found {q : Probe} (hv : focus q ∈ C.nodes) (hit : lookup f m q = some v) :
    v ∈ C.nodes ∧ ¬ f.Was m v := by
  cases q with
  | top w =>
    change f.nextChild m w = some v at hit
    have h := List.find?_some hit
    exact ⟨C.closed _ hv _ (List.mem_of_find?_eq_some hit),of_decide_eq_true h⟩
  | root i =>
    rw [lookup] at hit
    split at hit
    · contradiction
    · cases hit;exact ⟨hv,by assumption⟩

theorem Chart.Image.reply (g : C.Image s.mem m R) (hv : v ∈ C.nodes)
    (ptr : s.reg 30 = word b (C.ptr v)) :
    let t := execute CSR.reply s
    Reply f t (some v) ∧ C.Image t.mem (f.mark m v) R ∧ Frame C s t := by
  intro t
  have data := g.rows _ hv
  have mem : t.mem = (s.write (word b (C.ptr v)) (word b 1)).mem := by
    change (s.write (s.reg 30) (word b 1)).mem = _
    rw [ptr]
  refine ⟨⟨?_,?_,?_⟩,g.marked hv mem⟩
  · change s.mem (Bin.eval .add (s.reg 30) (word b 2)) = _
    rw [ptr,Parser.add,data.kind]
  · change s.mem (Bin.eval .add (Bin.eval .add (s.reg 30) (word b 2)) (word b 1)) = _
    rw [ptr,Parser.add,Parser.add,data.label]
  · change s.mem (Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 30) (word b 2))
      (word b 1)) (word b 1)) = _
    rw [ptr,Parser.add,Parser.add,Parser.add,data.mate]

theorem Chart.Image.report {q : Probe} (g : C.Image s.mem m R) (hv : focus q ∈ C.nodes)
    (ptr : s.reg 30 = word b (C.candidate (lookup f m q))) :
    let c := lookup f m q
    ∃ t n, Exec CSR.report s n t ∧
      n+C.balance (after f m c) R ≤ C.balance m R+18+C.fees.extra c ∧
      C.Image t.mem (after f m c) R ∧ Reply f t c ∧ Frame C s t := by
  intro c
  cases he : c with
  | none =>
    change s.reg 30 = word b (C.candidate c) at ptr
    rw [he,candidate] at ptr
    exact ⟨_,_,.no ptr .op,by simp [after,Fees.extra];omega,g,rfl,Frame.same rfl⟩
  | some v =>
    obtain ⟨hw,fresh⟩ := found hv (show lookup f m q = some v from he)
    change s.reg 30 = word b (C.candidate c) at ptr
    rw [he,candidate] at ptr
    have nz : s.reg 30 ≠ word b 0 := by rw [ptr];exact C.present hw
    obtain ⟨rep,new,fr⟩ := g.reply hw ptr
    refine ⟨_,_,.yes nz (block_exec _ _),?_,new,rep,fr⟩
    rw [after,C.credit fresh hw,show CSR.reply.length=9 from rfl]
    have := C.cost g hw
    omega

def Chart.engine (C : Chart b f) : Engine b f where
  code := code
  first := C.first
  lo := C.stop
  split := C.reserve.trans C.endBound
  fees := C.fees
  ok := fun v => v ∈ C.nodes
  closed := C.closed
  hold := C.hold
  stable := Chart.stable
  execute := by
    intro s m k q held safe access port
    obtain ⟨R,g,rfl⟩ := held
    have hv : focus q ∈ C.nodes := by cases q <;> exact safe
    obtain ⟨u,cpu₁,run₁,bnd₁,mem,addr,role⟩ := g.position hv port
    have inp : Port u q := by
      cases q <;> rw [Port,role,pos_preserves run₁] <;> exact port
    have g' : C.Image u.mem m R := by rw [mem];exact g
    obtain ⟨y,cpu₂,S,run₂,bnd₂,img,ptr,fr⟩ := g'.pick hv access addr inp
    obtain ⟨t,cpu₃,run₃,bnd₃,out,rep,frame⟩ := img.report hv ptr
    have he := Exec.seq run₁ (.seq run₂ run₃)
    refine ⟨t,_,_,he,?_,⟨S,out,rfl⟩,rep,preserves he,(Frame.same mem).trans (fr.trans frame)⟩
    dsimp only [fees] at *
    omega

theorem Chart.uniform (C : Chart b f) : C.engine.code = code := rfl

end WMI.Search.Emit.CSR
