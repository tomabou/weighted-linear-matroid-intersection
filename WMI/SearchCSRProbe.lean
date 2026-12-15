import WMI.SearchCSRScan

/-! # Descriptor addressing and single-probe cursor execution -/
namespace WMI.Search.Emit.CSR
open Cut Cut.Frozen Stack WMI.RAM

variable {b r n p k a : ℕ} {f : Frozen} {v w : Node} {m : Marks} {s t : State b}
variable {x y : Word b → Word b} {xs ys : Seen} {R : Node → Seen}
variable {C : Chart b f}

def location : List Op :=
  [.lit 35 0,.load 35 35,.lit 36 1,.load 36 36,
   .lit 30 2,.alu .add 30 30 36,
   .lit 37 18,.alu .mul 38 35 36,.alu .mul 37 37 38,.alu .add 30 30 37,
   .lit 37 64,.alu .add 38 36 35,.alu .mul 38 37 38,.alu .add 30 30 38,
   .alu .mul 38 37 22,.alu .add 30 30 38,
   .lit 37 8,.alu .mul 37 37 34,.alu .add 30 30 37]
def position : Cmd := .seq (.branch 21 (.op (.mov 34 21)) (.op (.lit 34 3))) (block location)

def beginRow : List Op := [.lit 31 1,.alu .add 31 30 31,.load 32 31,.lit 33 1]
def top : Cmd := .seq (block beginRow) (.seq scan (.op (.store 31 32)))
def root : Cmd := .seq (.op (.load 33 30)) (.branch 33 (.op (.lit 30 0)) .skip)
def pick : Cmd := .branch 21 top root

def focus : Probe → Node
  | .root g => .source false g
  | .top v => v

theorem knd_nz (hv : v ∈ C.nodes) : word b (knd v) ≠ word b 0 := by
  have hs := C.cap hv
  unfold Chart.ptr slot at hs
  apply nz
  · rcases v with ⟨_|_,g⟩|⟨_|_,g⟩ <;> simp [knd]
  · omega

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.mul_mod]

theorem locate (g : C.Image s.mem m R) (role : s.reg 34 = word b (knd v))
    (label : s.reg 22 = word b (Parser.label v)) :
    (execute location s).reg 30 = word b (C.ptr v) := by
  let t := execute location s
  have a : t.reg 35 = word b C.r := g.rank
  have d : t.reg 36 = word b C.n := g.width
  have head : Bin.eval .add (Bin.eval .add (word b 2) (t.reg 36))
      (Bin.eval .mul (word b 18) (Bin.eval .mul (t.reg 35) (t.reg 36))) =
      word b (2+C.n+18*(C.r*C.n)) := by
    rw [a,d,mul,mul,Parser.add,Parser.add]
  change Bin.eval .add (Bin.eval .add (Bin.eval .add
    (Bin.eval .add (Bin.eval .add (word b 2) (t.reg 36))
      (Bin.eval .mul (word b 18) (Bin.eval .mul (t.reg 35) (t.reg 36))))
    (Bin.eval .mul (word b 64) (Bin.eval .add (t.reg 36) (t.reg 35))))
    (Bin.eval .mul (word b 64) (s.reg 22))) (Bin.eval .mul (word b 8) (s.reg 34)) = _
  rw [head,a,d,label,role,Parser.add,mul,mul,mul,Parser.add,Parser.add,Parser.add]
  rfl

theorem Chart.Image.position {q : Probe} (g : C.Image s.mem m R)
    (hv : focus q ∈ C.nodes) (port : Port s q) :
    ∃ t clocks, Exec CSR.position s clocks t ∧ clocks ≤ 22 ∧
      t.mem=s.mem ∧ t.reg 30 = word b (C.ptr (focus q)) ∧ t.reg 21=s.reg 21 := by
  cases q with
  | root i =>
    exact ⟨_,_,.seq (.no port.1 .op) (block_exec _ _),by decide,rfl,
      locate (s:=Op.exec (.lit 34 3) s) g rfl port.2,rfl⟩
  | top v =>
    have nz : s.reg 21 ≠ word b 0 := by rw [port.1];exact knd_nz hv
    exact ⟨_,_,.seq (.yes nz .op) (block_exec _ _),by decide,rfl,
      locate (s:=Op.exec (.mov 34 21) s) g port.1 port.2,rfl⟩

theorem Chart.Image.row {v : Node} (g : C.Image s.mem m R) (hv : v ∈ C.nodes)
    (seen : f.Was m v) (query : s.reg 30 = word b (C.ptr v)) :
    ∃ (t : State b) (n : ℕ) (S : Node → Seen), Exec top s n t ∧
      n+C.balance m S ≤ C.balance m R + 13 ∧ C.Image t.mem m S ∧
      t.reg 30 = word b (C.candidate (f.nextChild m v)) ∧ Frame C s t := by
  obtain ⟨p,cell,lo,hi,tape⟩ := (g.rows _ hv).tape
  let u := execute beginRow s
  have port : u.reg 31 = word b (C.ptr v+1) := by
    change Bin.eval .add (s.reg 30) (word b 1) = _
    rw [query,Parser.add]
  have cursor : u.reg 32 = word b p := by
    change s.mem (u.reg 31) = _
    rw [port,cell]
  obtain ⟨past,e,old⟩ := g.prefixSeen v hv
  have pool (w : Node) (hw : w ∈ R v) : w ∈ C.nodes :=
    C.closed _ hv _ (by rw [e];simp [hw])
  have known : f.nextChild m v = firstFresh f m (R v) := by
    have none : past.find? (fun w => decide (¬ f.Was m w)) = none :=
      List.find?_eq_none.mpr (fun w hw => by simp [old w hw])
    rw [nextChild,e,List.find?_append,none];rfl
  obtain ⟨y,n,pre,rest,run,charge,split,skip,mem,addr,who,rem⟩ :=
    Chart.Image.scan (s:=u) g tape lo hi pool cursor C.one
  let t := Op.exec (.store 31 32) y
  have out : t.mem = (s.write (word b (C.ptr v+1)) (word b (p+pre.length))).mem := by
    change (y.write (y.reg 31) (y.reg 32)).mem = _
    rw [scan_keeps run,port,addr]
    change y.mem = s.mem at mem
    unfold State.write
    simp only [mem]
  rw [split,List.length_append] at hi
  obtain ⟨image,frame,balance⟩ := g.advance hv seen split skip (by omega) (by omega) rem out
  refine ⟨t,_,_,.seq (block_exec _ _) (.seq run .op),?_,image,?_,frame⟩
  · rw [show beginRow.length=4 from rfl];omega
  · rw [known];exact who

theorem Chart.Image.pick {q : Probe} (g : C.Image s.mem m R)
    (hv : focus q ∈ C.nodes) (permit : Access f m q)
    (query : s.reg 30 = word b (C.ptr (focus q))) (port : Port s q) :
    ∃ (t : State b) (n : ℕ) (S : Node → Seen), Exec CSR.pick s n t ∧
      n+C.balance m S ≤ C.balance m R + 15 ∧ C.Image t.mem m S ∧
      t.reg 30 = word b (C.candidate (lookup f m q)) ∧ Frame C s t := by
  cases q with
  | top v =>
    obtain ⟨t,n,S,run,h,img,result,fr⟩ := g.row hv permit query
    have nz : s.reg 21 ≠ word b 0 := by rw [port.1];exact knd_nz hv
    exact ⟨t,_,S,.yes nz run,by omega,img,result,fr⟩
  | root i =>
    let u := Op.exec (.load 33 30) s
    have flag : u.reg 33 = word b (bit f m (.source false i)) := by
      change s.mem (s.reg 30) = _
      rw [query,g.mark _ hv];rfl
    by_cases old : f.Was m (.source false i)
    · simp [bit,old] at flag
      have nz : u.reg 33 ≠ word b 0 := by rw [flag];exact C.one
      rw [lookup,ite_eq_left old]
      exact ⟨_,_,R,.no port.1 (.seq .op (.yes nz .op)),by omega,g,rfl,Frame.same rfl⟩
    · simp [bit,old] at flag
      rw [lookup,ite_eq_right old]
      exact ⟨_,_,R,.no port.1 (.seq .op (.no flag .skip)),by omega,g,query,Frame.same rfl⟩

end WMI.Search.Emit.CSR
