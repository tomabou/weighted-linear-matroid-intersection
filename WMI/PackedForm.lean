import WMI.PackedAffine

/-!
# A generated vector linear form

One form has a fixed list of coefficient offsets. The coefficient bank,
number of lanes, wire counts, source vector address, previous sum and
work area are runtime parameters. Each term emits a multiplication stream
and an addition stream; neither gate stream is loaded on entry.

The registers r50,...,r55 are bank, source, scratch, accumulator, stride,
and vector length. The tape cursor is r20. An accumulator stride zero
broadcasts one cell (in particular, the literal zero). Each subsequent
accumulator is a fresh unit-stride vector. Scratch consumes 2n wires per
term, where n is the runtime vector length, not the field card.
-/

namespace WMI.Packed.Form
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Affine

variable {F : Type} {m n b q pc a : ℕ} {s t : State b}

structure Pos where
  bank : ℕ
  src : ℕ
  dst : ℕ
  acc : ℕ
  step : ℕ

def Pos.next (p : Pos) (n : ℕ) : Pos :=
  ⟨p.bank,p.src+n,p.dst+n+n,p.dst+n,1⟩

structure Fits (m n : ℕ) (p : Pos) (a : ℕ) : Prop where
  coeff : p.bank+a < p.dst
  source : p.src+n ≤ p.dst
  prev : ∀ i : Fin n, p.acc+i.val*p.step < p.dst
  room : p.dst+n+n ≤ m

variable {p : Pos}

def scaleBlock (h : Fits m n p a) : Batch m n where
  op := true
  p := ⟨p.bank+a,p.src,p.dst⟩
  d := ⟨0,1,1⟩
  l := fun _ => ⟨p.bank+a,by have := h.coeff; have := h.room; omega⟩
  r := fun i => ⟨p.src+i.val,by have := h.source; have := h.room; omega⟩
  out := fun i => ⟨p.dst+i.val,by have := h.room; omega⟩
  left := by intros; simp
  right := by intros; simp
  dest := by intros; simp
  inj := by intro i j he; simp at he; omega
  sepL := by intros; simp; have := h.coeff; omega
  sepR := by intros; simp; have := h.source; omega

def sumBlock (h : Fits m n p a) : Batch m n where
  op := false
  p := ⟨p.acc,p.dst,p.dst+n⟩
  d := ⟨p.step,1,1⟩
  l := fun i => ⟨p.acc+i.val*p.step,by have := h.prev i; have := h.room; omega⟩
  r := (scaleBlock h).out
  out := fun i => ⟨p.dst+n+i.val,by have := h.room; omega⟩
  left := fun _ => rfl
  right := by intros; simp [scaleBlock]
  dest := by intros; simp
  inj := by intro i j he; simp at he; omega
  sepL := by intro i j; simp; have := h.prev i; omega
  sepR := by intro i j; simp [scaleBlock]; omega

def term (h : Fits m n p a) : List (Gate m) := trace (scaleBlock h) ++ trace (sumBlock h)

@[simp] theorem term_length (h : Fits m n p a) : (term h).length = n+n := by simp [term]

def Ready (s : State b) (p : Pos) (pc n : ℕ) : Prop :=
  s.reg 20 = word b pc ∧ s.reg 50 = word b p.bank ∧ s.reg 51 = word b p.src ∧
  s.reg 52 = word b p.dst ∧ s.reg 53 = word b p.acc ∧ s.reg 54 = word b p.step ∧
  s.reg 55 = word b n

def setupMul (a : ℕ) : List Op :=
  [.lit 22 a, .alu .add 22 50 22, .mov 23 51, .mov 24 52,
    .lit 21 1, .lit 28 0, .lit 29 1, .lit 30 1, .mov 31 55]

def setupAdd : List Op :=
  [.lit 21 0,.mov 22 53,.mov 23 52,.alu .add 24 52 55,.mov 28 54,
    .lit 29 1,.lit 30 1,.mov 31 55]

def bump : List Op :=
  [.alu .add 51 51 55,.alu .add 53 52 55,.alu .add 52 53 55,.lit 54 1]

def emitTerm (q a : ℕ) : Cmd :=
  .seq (block (setupMul a)) (.seq (stream q)
    (.seq (block setupAdd) (.seq (stream q) (block bump))))

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul_ready (h : Fits m n p a) (r : Ready s p pc n) :
    let B := scaleBlock h
    Prep (execute (setupMul a) s) pc B.op B.p B.d (trace B).length := by
  intro B
  rw [trace_length]
  obtain ⟨hp,hx,hy,hz,_,_,hn⟩ := r
  refine ⟨hp,rfl,?_,hy,hz,rfl,rfl,rfl,hn⟩
  change Bin.eval .add (s.reg 50) (word b a) = word b (p.bank+a)
  rw [hx,add]

private theorem add_ready (h : Fits m n p a) (r : Ready s p pc n) :
    let B := sumBlock h
    Prep (execute setupAdd s) pc B.op B.p B.d (trace B).length := by
  intro B
  rw [trace_length]
  obtain ⟨hp,_,_,hz,ha,hd,hn⟩ := r
  refine ⟨hp,rfl,ha,hz,?_,hd,rfl,rfl,hn⟩
  change Bin.eval .add (s.reg 52) (s.reg 55) = word b (p.dst+n)
  rw [hz,hn,add]

private theorem stream_ready (r : Ready s p pc n) {pc' k : ℕ}
    (he : Exec (stream q) s k t) (hp : t.reg 20 = word b pc') :
    Ready t p pc' n := by
  obtain ⟨_,hx,hy,hz,ha,hd,hn⟩ := r
  exact ⟨hp,(Rows.saved he 50 rfl).trans hx,(Rows.saved he 51 rfl).trans hy,
    (Rows.saved he 52 rfl).trans hz,(Rows.saved he 53 rfl).trans ha,
    (Rows.saved he 54 rfl).trans hd,(Rows.saved he 55 rfl).trans hn⟩

private theorem bump_ready (r : Ready s p pc n) :
    Ready (execute bump s) (p.next n) pc n := by
  obtain ⟨hp,hx,hy,hz,_,_,hn⟩ := r
  refine ⟨hp,hx,?_,?_,?_,rfl,hn⟩
  · change Bin.eval .add (s.reg 51) (s.reg 55) = word b (p.src+n)
    rw [hy,hn,add]
  · change Bin.eval .add (Bin.eval .add (s.reg 52) (s.reg 55)) (s.reg 55) = word b (p.dst+n+n)
    rw [hz,hn,add,add]
  · change Bin.eval .add (s.reg 52) (s.reg 55) = word b (p.dst+n)
    rw [hz,hn,add]

private theorem same {s' t' : State b} {c : Codec F} {gs : List (Gate m)}
    (hw : Written c s t pc gs) (hs : s'.mem = s.mem) (ht : t'.mem = t.mem)
    (hp : t'.reg 20 = t.reg 20) : Written c s' t' pc gs := by
  refine ⟨hw.fit,?_,?_,hp.trans hw.cursor⟩
  · have hl := hw.data
    clear hw
    induction gs generalizing pc with
    | nil => trivial
    | cons g gs ih =>
      rw [Loaded,ht]
      exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,ih hl.2.2.2.2⟩
  · intro i hi
    rw [ht,hs]
    exact hw.frame i hi

theorem emitTerm_exec (c : Codec F) (h : Fits m n p a) (r : Ready s p pc n)
    (fit : pc+4*(n+n) ≤ 2^b) :
    ∃ t, Exec (emitTerm c.symbols.length a) s (23+38*n) t ∧
      Written c s t pc (term h) ∧ Ready t (p.next n) (pc+4*(n+n)) n := by
  let x := execute (setupMul a) s
  have rx : Ready x p pc n := r
  let M := scaleBlock h
  let A := sumBlock h
  obtain ⟨u,hu,wu⟩ := stream_exec c (pattern M) (mul_ready h r) (by rw [trace_length]; omega)
  have ru := stream_ready rx hu wu.cursor
  let y := execute setupAdd u
  have ry : Ready y p (pc+4*(trace M).length) n := ru
  obtain ⟨v,hv,wv⟩ := stream_exec c (pattern A) (add_ready h ru)
    (by rw [trace_length, trace_length]; omega)
  have rv := stream_ready ry hv wv.cursor
  let t := execute bump v
  have wu' : Written c s u pc (trace M) := same wu rfl rfl rfl
  have wv' : Written c u t (pc+4*(trace M).length) (trace A) := same wv rfl rfl rfl
  have he := Exec.seq (block_exec (setupMul a) s) (Exec.seq hu
    (Exec.seq (block_exec setupAdd u) (Exec.seq hv (block_exec bump v))))
  have rt := bump_ready rv
  rw [trace_length,trace_length] at rt
  rw [trace_length,trace_length,show (setupMul a).length = 9 by rfl,
    show setupAdd.length = 8 by rfl,show bump.length = 4 by rfl] at he
  rw [show pc+4*n+4*n = pc+4*(n+n) by omega] at rt
  rw [show 9+(1+19*n+(8+(1+19*n+4)))=23+38*n by omega] at he
  exact ⟨t,he,wu'.append wv',rt⟩

def Valid (m n : ℕ) : Pos → List ℕ → Prop
  | _, [] => True
  | p, a :: as => Fits m n p a ∧ Valid m n (p.next n) as

def tape (m n : ℕ) (p : Pos) : (as : List ℕ) → Valid m n p as → List (Gate m)
  | [], _ => []
  | _ :: as, h => term h.1 ++ tape m n (p.next n) as h.2

def code (q : ℕ) : List ℕ → Cmd
  | [] => .skip
  | a :: as => .seq (emitTerm q a) (code q as)

def finish (n : ℕ) (p : Pos) : List ℕ → Pos
  | [] => p
  | _ :: as => finish n (p.next n) as

variable {as : List ℕ}

theorem tape_length (h : Valid m n p as) :
    (tape m n p as h).length = as.length*(n+n) := by
  induction as generalizing p with
  | nil => simp [tape]
  | cons a as ih => rw [tape,List.length_append,term_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem emit_exec (c : Codec F) (h : Valid m n p as) (r : Ready s p pc n)
    (fit : pc+4*(as.length*(n+n)) ≤ 2^b) :
    ∃ t, Exec (code c.symbols.length as) s (as.length*(23+38*n)) t ∧
      Written c s t pc (tape m n p as h) ∧
      Ready t (finish n p as) (pc+4*(as.length*(n+n))) n := by
  induction as generalizing p s pc with
  | nil =>
    simp only [code,List.length_nil,Nat.zero_mul,tape, Nat.mul_zero,Nat.add_zero,finish]
    exact ⟨s,.skip,⟨by simpa using fit,trivial,fun _ _ => rfl,r.1⟩,r⟩
  | cons a as ih =>
    rw [List.length_cons,Nat.succ_mul as.length] at fit
    obtain ⟨u,hu,wu,ru⟩ := emitTerm_exec c h.1 r (by omega)
    obtain ⟨v,hv,wv,rv⟩ := ih h.2 ru (by omega)
    rw [List.length_cons,Nat.succ_mul,Nat.succ_mul as.length (n+n),
      Nat.add_comm (as.length*(23+38*n)),show pc+4*(as.length*(n+n)+(n+n)) =
        pc+4*(n+n)+4*(as.length*(n+n)) by omega]
    rw [show pc+4*(n+n) = pc+4*(term h.1).length by rw [term_length]] at wv
    exact ⟨v,.seq hu hv,wu.append wv,rv⟩

def At (v : Values F m) (k : ℕ) (x : F) : Prop :=
  ∀ i : Fin m, i.val = k → v i = some x

def Keeps (v u : Values F m) (d : ℕ) : Prop :=
  ∀ i : Fin m, i.val < d → u i = v i

theorem Keeps.at_eq {v u : Values F m} {d i : ℕ} {x : F}
    (h : Keeps v u d) (hi : i < d) (hv : At v i x) : At u i x :=
  fun j hj => (h j (hj ▸ hi)).trans (hv j hj)

private theorem trace_keeps (B : Batch m n) (d : ℕ) (hb : ∀ i, d ≤ (B.out i).val)
    (add mul : F → F → F) (v : Values F m) :
    Keeps v (eval add mul (trace B) v) d := by
  have hh (xs : List (Fin n)) (u : Values F m) :
      Keeps u (eval add mul (xs.map (gate B)) u) d := by
    induction xs generalizing u with
    | nil => exact fun _ _ => rfl
    | cons i xs ih =>
      intro j hj
      have hn : j ≠ B.out i := Fin.ne_of_val_ne (by have := hb i; omega)
      exact (ih ((gate B i).step add mul u) j hj).trans (by simp [gate,Gate.step,hn])
  exact hh _ v

variable [Semiring F]

def exec := fun gs v => eval (m := m) (· + ·) (· * ·) gs (v : Values F m)

theorem term_effect (h : Fits m n p a) {v : Values F m}
    {x z : Fin n → F} {u : F}
    (hc : At v (p.bank+a) u)
    (hx : ∀ i : Fin n, At v (p.src+i.val) (x i))
    (hz : ∀ i : Fin n, At v (p.acc+i.val*p.step) (z i)) :
    let t := exec (term h) v
    Keeps v t p.dst ∧
      ∀ i : Fin n, At t ((p.next n).acc+i.val*(p.next n).step) (z i + u*x i) := by
  let M := scaleBlock h
  let A := sumBlock h
  let w := exec (trace M) v
  have hm : Keeps v w p.dst := trace_keeps M _ (fun i => Nat.le_add_right _ _) _ _ _
  have ha : Keeps w (exec (trace A) w) p.dst :=
    trace_keeps A _ (fun i => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _ _ _
  have hv : exec (term h) v = exec (trace A) w := by simp [exec,term,eval,w,A,M]
  rw [hv]
  refine ⟨fun i hi => (ha i hi).trans (hm i hi),?_⟩
  have hm' (i : Fin n) : w (M.out i) = some (u*x i) :=
    eval_trace M (· + ·) (· * ·) v (fun _ => u) x
      (fun _ => hc _ rfl) (fun i => hx i _ rfl) i
  have ha' (i : Fin n) : exec (trace A) w (A.out i) = some (z i + u*x i) :=
    eval_trace A (· + ·) (· * ·) w z (fun i => u*x i)
      (fun j => hm.at_eq (h.prev j) (hz j) _ rfl) hm' i
  intro i j hj
  have he : j = A.out i := Fin.ext (by simpa [A,sumBlock,Pos.next] using hj)
  rw [he]
  exact ha' i

structure Inputs (v : Values F m) (p : Pos) (as : List ℕ)
    (c : ℕ → F) (x : ℕ → Fin n → F) (z : Fin n → F) : Prop where
  space : p.src + as.length*n ≤ p.dst
  coeff : ∀ a ∈ as, p.bank+a < p.dst ∧ At v (p.bank+a) (c a)
  src : ∀ j < as.length, ∀ i : Fin n, At v (p.src+j*n+i.val) (x j i)
  acc : ∀ i : Fin n, At v (p.acc+i.val*p.step) (z i)

def dot (c : ℕ → F) (x : ℕ → Fin n → F) (z : Fin n → F)
    (as : List ℕ) (i : Fin n) : F :=
  z i + ((List.finRange as.length).map (fun j => c (as.get j) * x j.val i)).sum

private theorem dot_cons (c : ℕ → F) (x : ℕ → Fin n → F) (z : Fin n → F)
    (a : ℕ) (as : List ℕ) (i : Fin n) :
    dot c x z (a :: as) i =
      dot c (fun j => x (j+1)) (fun i => z i + c a*x 0 i) as i := by
  simp [dot,List.finRange_succ,List.map_map,Function.comp_def,add_assoc]

theorem tape_effect (h : Valid m n p as) {v : Values F m}
    {c : ℕ → F} {x : ℕ → Fin n → F} {z : Fin n → F}
    (hi : Inputs v p as c x z) :
    let t := exec (tape m n p as h) v
    let f := finish n p as
    Keeps v t p.dst ∧
      ∀ i : Fin n, At t (f.acc+i.val*f.step) (dot c x z as i) := by
  induction as generalizing p v x z with
  | nil => exact ⟨fun _ _ => rfl,fun i => by simpa [dot,finish,exec,eval,tape] using hi.acc i⟩
  | cons a as ih =>
    let u := exec (term h.1) v
    have hs (i : Fin n) : At v (p.src+i.val) (x 0 i) := by
      simpa using hi.src 0 (by simp) i
    obtain ⟨hu,hz⟩ := term_effect h.1 (hi.coeff a List.mem_cons_self).2 hs hi.acc
    have hbound := hi.space
    rw [List.length_cons,Nat.succ_mul] at hbound
    have hh : Inputs u (p.next n) as c (fun j => x (j+1)) (fun i => z i + c a*x 0 i) := by
      refine ⟨by simp [Pos.next]; omega,?_,?_,hz⟩
      · intro b hb
        obtain ⟨hb',hv⟩ := hi.coeff b (List.mem_cons_of_mem _ hb)
        exact ⟨by simp [Pos.next]; omega,hu.at_eq hb' hv⟩
      · intro j hj i
        have h₀ := hi.src (j+1) (by simp; omega) i
        rw [Nat.succ_mul,show p.src+(j*n+n)=p.src+n+j*n by omega] at h₀
        have h₁ := Nat.mul_le_mul_right n (show j+1 ≤ as.length by omega)
        rw [Nat.succ_mul] at h₁
        exact hu.at_eq (by simp only [Pos.next]; omega) h₀
    obtain ⟨hf,ho⟩ := ih h.2 hh
    have ht : exec (tape m n p (a::as) h) v = exec (tape m n (p.next n) as h.2) u := by
      simp [exec,tape,eval,u]
    rw [ht]
    refine ⟨fun i hi => (hf i (by simp [Pos.next]; omega)).trans (hu i hi), fun i => ?_⟩
    rw [dot_cons]
    exact ho i

omit [Semiring F] in
theorem preserves (q : ℕ) (as : List ℕ) (z : Reg)
    (hz : z.val < 20 ∨ (31 < z.val ∧ z.val < 51) ∨ 54 < z.val) :
    Rows.saves z (code q as) = true := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [code,Rows.saves,ih,Bool.and_true]
    simp only [emitTerm,setupMul,setupAdd,stream,emit,advance,bump,block,
      Rows.saves,Rows.silent,Bool.and_eq_true,bne_iff_ne,ne_eq,Fin.ext_iff]
    norm_num
    repeat' apply And.intro
    all_goals omega

end WMI.Packed.Form
