import WMI.SearchAtomHigh

/-!
# Direct upper discovery from the output of SeedRAM

At a high atom each seed is an unpaired marker and a source
attempt. The emitted record of SeedRAM contains the classification.
No descriptor array, adjacency, packet tape, or output size is
needed to get the first high queries.
-/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}

open Cut
variable {f : Frozen} {top : ℕ} {i : Bool} {seed : Seed} {ss : List Seed}


def seedMode (a : Seed) : Mode :=
  if a.2.isRight then .defer false false else .src false

def seedTree (a : Seed) : Skeleton :=
  .seq (.emit (.frame (.marker a.1)))
    (template true (Parser.label (Stack.forget a.2)) (seedMode a))

def grab : List Op :=
  [.load 7 0,.alu .add 0 0 6,.load 11 0,.alu .add 0 0 6,.load 9 0,
    .alu .add 0 0 6,.alu .sub 1 1 6,.lit 8 0]

def pass := Cmd.branch 9
  (compileTree (template true 0 (.defer false false)))
  (compileTree (template true 0 (.src false)))
def bootStep := Cmd.seq (block grab) (.seq (block emit) (.seq (.op (.mov 7 11)) pass))
def bootLoop := Cmd.loop 1 bootStep
def boot := Cmd.seq (block [.mov 0 142,.mov 1 152,.lit 3 0,.lit 6 1]) bootLoop

def size (a : Seed) (n : ℕ) := Parser.label (Stack.forget a.2) < n

theorem root (h : Ready J s p (seed::ss).length d c m)
    (data : SeedRAM.Record s p seed)
    (small : size seed J.n)
    (room : p+3*(seed::ss).length ≤ J.z)
    (fit : d + 2*(scan (seedTree seed) m).1.length < 2^b) :
    let z := scan (seedTree seed) m
    ∃ t k, Exec bootStep s k t ∧ k ≤ 62 ∧ Out J s t d z.1 ∧
      Ready J t (p+3) ss.length (d+2*z.1.length) (c+z.1.length) z.2 := by
  obtain ⟨g,v,mark,key,low⟩ := data
  let u := execute grab s
  have width := h.widthOK
  have hi := h.fit
  have lo := h.gap
  rw [List.length_cons] at room
  have ready : Live J u (p+3) ss.length d c seed.1 m := by
    refine ⟨⟨⟨?_,?_,h.dest,h.count,h.base,h.marks,h.one⟩,
      h.data,h.widthOK,h.gap,h.fit⟩,?_⟩
    · change Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 0) (s.reg 6)) (s.reg 6))
        (s.reg 6) = _
      rw [h.read,h.one,Parser.add,Parser.add,Parser.add]
    · change Bin.eval .sub (s.reg 1) (s.reg 6) = _
      rw [h.left,h.one,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
    · change s.mem (s.reg 0) = _
      rw [h.read,←mark,word_round]
  have label : u.reg 11 = word b (Parser.label (Stack.forget seed.2)) := by
    change s.mem (Bin.eval .add (s.reg 0) (s.reg 6)) = _
    rw [h.read,h.one,Parser.add,v,Parser.label,←key,word_round]
  have flag : (u.reg 9).val = seed.2.isRight.toNat := by
    change (s.mem (Bin.eval .add (Bin.eval .add (s.reg 0) (s.reg 6)) (s.reg 6))).val = _
    rw [h.read,h.one,Parser.add,Parser.add,low]
  simp only [seedTree,scan,List.singleton_append,List.length_cons] at fit ⊢
  obtain ⟨out,post⟩ := ready.out (x:=.frame (.marker seed.1)) (by omega) rfl rfl
  let y := (Op.mov 7 11).exec (execute emit u)
  have live : Live J y (p+3) ss.length (d+2) (c+1)
      (Parser.label (Stack.forget seed.2)) m :=
    ⟨⟨⟨post.read,post.left,post.dest,post.count,post.base,post.marks,post.one⟩,
      post.data,post.widthOK,post.gap,post.fit⟩,label⟩
  have step : y.reg 9 = u.reg 9 := rfl
  obtain ⟨local',_,time⟩ := template_ok true (Parser.label (Stack.forget seed.2)) (seedMode seed)
  obtain ⟨t,k,ex,cost,wrt,next⟩ := compile_tree _ live small local' (by omega)
  rw [independence] at ex
  obtain ⟨v',go,spend⟩ : ∃ v', Exec pass y v' t ∧ v' ≤ k+2 := by
    unfold seedMode at ex
    split at ex
    · rename_i e
      refine ⟨_,.yes ?_ ex,by omega⟩
      rw [step];intro eq
      rw [eq,word_val,Nat.zero_mod,e] at flag
      contradiction
    · rename_i e
      refine ⟨_,.no ?_ ex,by omega⟩
      rw [step];apply Fin.ext
      rw [flag,word_val,Nat.zero_mod,Bool.eq_false_iff.mpr e]
      rfl
  have merged := out.seq (wrt.before (t:=y) (s:=execute emit u)
    (fun _ _ => rfl)) ready.gap post.fit
  refine ⟨t,_,.seq (block_exec _ _) (.seq (block_exec _ _) (.seq .op go)),
    ?_,merged.before (s:=s) (fun _ _ => rfl),?_⟩
  · change 8+(5+(1+v')) ≤ _
    omega
  · rw [show ∀ n : ℕ, d+2*(n+1)=d+2+2*n from fun n => by omega,
      show ∀ n : ℕ, c+(n+1)=c+1+n from fun n => by omega]
    exact next.toReady


theorem boot_length (ss : List Seed) (m : Seen) :
    (scan (forest seedTree ss) m).1.length ≤ 4*ss.length := by
  apply (length_bound _ _).trans
  induction ss with
  | nil => exact le_rfl
  | cons x xs ih =>
    have w : width (seedTree x) ≤ 4 := by
      unfold seedTree seedMode
      split <;> simp [width,template,source]
    rw [forest,width,List.length_cons];omega

theorem seed_frame (data : SeedRAM.Tape s p ss)
    (fit : J.z < 2^b) (room : p+3*ss.length ≤ J.z)
    (fr : ∀ u : Word b, u.val < J.z → t.mem u=s.mem u) :
    SeedRAM.Tape t p ss := by
  induction ss generalizing p with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨⟨g,src,mark,label,bit⟩,other⟩ := data
    refine ⟨⟨g,src,?_,?_,?_⟩,ih other (by omega)⟩
    all_goals rwa [fr _ (by rw [word_exact (by omega)];omega)]

theorem boot_exec (h : Ready J s p ss.length d c m)
    (data : SeedRAM.Tape s p ss) (small : ∀ a ∈ ss, size a J.n)
    (room : p+3*ss.length ≤ J.z)
    (fit : d + 2*(scan (forest seedTree ss) m).1.length < 2^b) :
    let z := scan (forest seedTree ss) m
    ∃ t k, Exec bootLoop s k t ∧ k ≤ 64*ss.length+1 ∧ Out J s t d z.1 ∧
      Ready J t (p+3*ss.length) 0 (d+2*z.1.length) (c+z.1.length) z.2 := by
  induction ss generalizing s p d c m with
  | nil => exact ⟨s,1,.stop h.left,by simp,⟨trivial,fun _ _ _ => rfl⟩,h⟩
  | cons x xs ih =>
    have cap := h.fit
    have gap := h.gap
    have cont : s.reg 1 ≠ word b 0 := by
      rw [h.left,List.length_cons]
      rw [List.length_cons] at room
      exact Emit.nz (by omega) (by omega)
    simp only [forest,scan,List.length_append,List.length_cons] at fit ⊢
    obtain ⟨u,j,go,le,out,post⟩ := root h data.1 (small x (List.mem_cons_self ..)) room (by omega)
    rw [List.length_cons] at room
    have tail := seed_frame (J:=J) data.2 (by omega) (by omega) (out.prior h.gap)
    obtain ⟨t,k,ex,cost,wrt,done⟩ := ih post tail (List.forall_mem_cons.mp small).2
      (by omega) (by omega)
    refine ⟨t,_,.more cont go ex,by omega,out.seq wrt gap post.fit,?_⟩
    rw [show p+3*(xs.length+1) = p+3+3*xs.length by omega,Nat.mul_add,
      ← Nat.add_assoc d,← Nat.add_assoc c]
    exact done

structure Boot (J : Job) (s : State b) (p d : ℕ) (ss : List Seed) : Prop where
  cursor : s.reg 142 = word b p
  left : s.reg 152 = word b ss.length
  dest : s.reg 2 = word b d
  marks : s.reg 5 = word b J.z
  fresh : Marks J s []
  data : SeedRAM.Tape s p ss
  small : ∀ u ∈ ss, size u J.n
  room : p+3*ss.length ≤ J.z
  gap : J.z+8*J.n ≤ d
  fit : d+8*ss.length < 2^b
  widthOK : 30 < 2^b

theorem generate (h : Boot J s p d ss) :
    let z := scan (forest seedTree ss) []
    ∃ t k, Exec boot s k t ∧ k ≤ 64*ss.length+5 ∧ Out J s t d z.1 ∧
      (t.reg 3).val = z.1.length ∧ Marks J t z.2 := by
  let u := execute [.mov 0 142,.mov 1 152,.lit 3 0,.lit 6 1] s
  let B := {J with a := (s.reg 4).val}
  have fit := h.fit
  have gap := h.gap
  have h' : Ready B u p ss.length d 0 [] :=
    ⟨⟨h.cursor,h.left,h.dest,rfl,(word_round _).symm,h.marks,rfl⟩,
      h.fresh,h.widthOK,gap,by omega⟩
  have data := seed_frame (t:=u) (J:=J) h.data (by omega) h.room (fun _ _ => rfl)
  have count := boot_length ss []
  obtain ⟨t,k,go,cost,out,post⟩ := boot_exec h' data h.small h.room (by omega)
  have out' : Out J u t d (scan (forest seedTree ss) []).1 := out
  refine ⟨t,_,.seq (block_exec _ _) go,?_,out'.before (fun _ _ => rfl),?_,post.data⟩
  · change 4+k ≤ _
    omega
  · rw [post.count,Nat.zero_add,word_exact (by omega)]

end WMI.Search.Atom
