import WMI.TensorElimRAM

/-! # Choose and append a normalized pivot using scalar Word-RAM

The residual vector is already stored as an ordinary scalar row. Read its
first nonzero coefficient (in increasing column order), and normalize with
the common field ROM. Only the target row and the target pivot-index cell
are written. A zero residual does not modify memory.
-/
namespace WMI.TensorPrune.ElimCommit
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.PivotCache.Word

variable {F : Type} [Field F] {b q : ℕ} {e : F ≃ Fin q} {s t : State b}

structure Args (s : State b) (x out index d times inv : ℕ) : Prop where
  src : s.reg 60 = word b x
  dst : s.reg 61 = word b out
  index : s.reg 62 = word b index
  count : s.reg 63 = word b d
  mulPtr : s.reg 64 = word b times
  invPtr : s.reg 65 = word b inv

structure Room (b q x out index d times inv : ℕ) : Prop where
  srcFit : x+d ≤ 2^b
  dstFit : out+d ≤ 2^b
  idxFit : index < 2^b
  countFit : d < 2^b
  qFit : q < 2^b
  oneFit : 1 < 2^b
  mulFit : times+q*q ≤ 2^b
  invFit : inv+q ≤ 2^b
  srcApart : x+d ≤ out ∨ out+d ≤ x
  mulApart : times+q*q ≤ out ∨ out+d ≤ times
  idxApart : index < out ∨ out+d ≤ index

def start (e : F ≃ Fin q) : List Op :=
  [.lit 66 (e 0).val,.lit 67 1,.mov 68 60,.mov 73 63,.lit 72 0,.lit 74 0,.lit 70 q]

def probe : List Op := [.load 76 68,.alu .eq 77 76 66]
def next : List Op := [.alu .add 68 68 67,.alu .add 72 72 67,.alu .sub 73 73 67]
def found : List Op := [.lit 74 1,.lit 73 0]
def scanStep : Cmd := .seq (block probe) (.branch 77 (block next) (block found))
def scan : Cmd := .loop 73 scanStep

structure ScanArgs (e : F ≃ Fin q) (s : State b) (x pos d : ℕ) : Prop where
  src : s.reg 68 = word b x
  pos : s.reg 72 = word b pos
  count : s.reg 73 = word b d
  flag : s.reg 74 = word b 0
  zero : s.reg 66 = enc e b 0
  one : s.reg 67 = word b 1

inductive Scanned (e : F ≃ Fin q) (s : State b) (pos : ℕ) (xs : List F) : Prop
  | miss (hz : ∀ i : Fin xs.length, xs[i.val] = 0)
      (flag : s.reg 74 = word b 0)
  | hit (i : Fin xs.length) (hne : xs[i.val] ≠ 0)
      (zeros : ∀ j : Fin xs.length, j.val < i.val → xs[j.val]=0)
      (flag : s.reg 74 = word b 1)
      (index : s.reg 72 = word b (pos+i.val))
      (val : s.reg 76 = enc e b xs[i.val])

omit [Field F] in
private theorem equalOp (x y : F) (hq : q < 2^b) :
    Bin.eval .eq (enc e b x) (enc e b y) = word b (if e x = e y then 1 else 0) := by
  unfold Bin.eval enc
  rw [word_exact ((e x).isLt.trans hq),word_exact ((e y).isLt.trans hq)]
  simp only [Fin.val_inj]

theorem scan_exec {x pos : ℕ} {xs : List F} (H : ScanArgs e s x pos xs.length)
    (src : Cells e s x xs) (fit : xs.length < 2^b)
    (hq : q < 2^b) (one : 1 < 2^b) :
    ∃ t k, Exec scan s k t ∧ k ≤ 9*xs.length+1 ∧ t.mem = s.mem ∧ Scanned e t pos xs := by
  induction xs generalizing s x pos with
  | nil =>
    exact ⟨s,1,.stop H.count,by simp,rfl,.miss (fun i => Fin.elim0 i) H.flag⟩
  | cons y ys ih =>
    let u := execute probe s
    have hu : u.reg 76 = enc e b y := by
      change s.mem (s.reg 68) = _
      rw [H.src]
      exact src.1
    have cmp : u.reg 77 = word b (if e y = e 0 then 1 else 0) := by
      change Bin.eval .eq (u.reg 76) (s.reg 66) = _
      rw [hu,H.zero,equalOp _ _ hq]
    have test : s.reg 73 ≠ word b 0 := by
      rw [H.count]
      exact wNonzero fit (by simp)
    by_cases hy : y = 0
    · let v := execute next u
      have hc : u.reg 77 ≠ word b 0 := by
        rw [cmp,hy,ite_eq_left rfl]
        exact wNonzero one (by decide)
      have V : ScanArgs e v (x+1) (pos+1) ys.length := by
        refine ⟨?_,?_,?_,H.flag,H.zero,H.one⟩
        · change Bin.eval .add (s.reg 68) (s.reg 67) = _
          rw [H.src,H.one,wAdd]
        · change Bin.eval .add (s.reg 72) (s.reg 67) = _
          rw [H.pos,H.one,wAdd]
        · change Bin.eval .sub (s.reg 73) (s.reg 67) = _
          rw [H.count,H.one,wSub fit (by simp)]
          simp
      obtain ⟨t,k,run,hk,hm,out⟩ := ih V (Cells.congr (s:=s) (t:=v) rfl src.2) (by simp at fit; omega)
      refine ⟨t,_,.more test (.seq (block_exec _ _) (.yes hc (block_exec _ _))) run,?_,hm,?_⟩
      · simp only [probe,next,List.length_cons,List.length_nil]; omega
      · cases out with
        | miss hz flag =>
          apply Scanned.miss _ flag
          intro j
          refine Fin.cases hy (fun a => ?_) j
          simpa using hz a
        | hit i nz zg f p a =>
          refine Scanned.hit i.succ (by simpa using nz) ?_ f ?_ (by simpa using a)
          · intro j
            refine Fin.cases (fun _ => hy) (fun c h => ?_) j
            simpa using zg c (by simpa using h)
          · simpa [Nat.add_assoc,Nat.add_comm 1 i.val] using p
    · let v := execute found u
      have hc : u.reg 77 = word b 0 := by
        rw [cmp,ite_eq_right (fun h => hy (e.injective h))]
      refine ⟨v,_,.more test (.seq (block_exec _ _) (.no hc (block_exec _ _))) (.stop rfl),?_,rfl,?_⟩
      · simp only [probe,found,List.length_cons,List.length_nil]; omega
      · refine Scanned.hit ⟨0,by simp⟩ hy (fun j hj => False.elim (Nat.not_lt_zero j.val hj))
          rfl ?_ hu
        change s.reg 72 = _
        simpa using H.pos


def normStart : List Op :=
  [.alu .add 71 65 76,.load 71 71,.mov 68 60,.mov 69 61,.mov 73 63]

def normBody : List Op :=
  [.load 76 68,.alu .mul 75 70 71,.alu .add 75 64 75,.alu .add 75 75 76,
    .load 76 75,.store 69 76,.alu .add 68 68 67,.alu .add 69 69 67,.alu .sub 73 73 67]

def normalize : Cmd := .loop 73 (block normBody)

def publish : List Op := [.store 62 72]

def finish : Cmd := .seq (block normStart) (.seq normalize (block publish))

def code (e : F ≃ Fin q) :=
  Cmd.seq (block (start e)) (.seq scan (.branch 74 finish .skip))

structure NormArgs (e : F ≃ Fin q) (s : State b)
    (x out d times : ℕ) (a : F) : Prop where
  src : s.reg 68 = word b x
  dst : s.reg 69 = word b out
  rem : s.reg 73 = word b d
  mulPtr : s.reg 64 = word b times
  scalar : s.reg 71 = enc e b a
  size : s.reg 70 = word b q
  one : s.reg 67 = word b 1

structure NormRoom (b q x out d times : ℕ) : Prop where
  srcFit : x+d ≤ 2^b
  dstFit : out+d ≤ 2^b
  countFit : d < 2^b
  mulFit : times+q*q ≤ 2^b
  srcApart : x+d ≤ out ∨ out+d ≤ x
  mulApart : times+q*q ≤ out ∨ out+d ≤ times

theorem Room.norm (H : Room b q x out index d times inv) : NormRoom b q x out d times :=
  ⟨H.srcFit,H.dstFit,H.countFit,H.mulFit,H.srcApart,H.mulApart⟩

private theorem NormRoom.next (H : NormRoom b q x out (d+1) times) :
    NormRoom b q (x+1) (out+1) d times := by
  cases H
  constructor <;> omega

theorem normStep {x out d times : ℕ} {a c : F}
    (H : NormArgs e s x out (d+1) times a) (R : NormRoom b q x out (d+1) times)
    (T : Table e (·*·) s times) (hc : s.mem (word b x) = enc e b c) :
    let v := execute normBody s
    NormArgs e v (x+1) (out+1) d times a ∧
      v.mem = (s.write (word b out) (enc e b (a*c))).mem := by
  intro v
  refine ⟨⟨?_,?_,?_,H.mulPtr,H.scalar,H.size,H.one⟩,?_⟩
  · change Bin.eval .add (s.reg 68) (s.reg 67) = _
    rw [H.src,H.one,wAdd]
  · change Bin.eval .add (s.reg 69) (s.reg 67) = _
    rw [H.dst,H.one,wAdd]
  · change Bin.eval .sub (s.reg 73) (s.reg 67) = _
    rw [H.rem,H.one,wSub R.countFit (by omega)]
    rfl
  · change (s.write (s.reg 69) (s.mem (Bin.eval .add
      (Bin.eval .add (s.reg 64) (Bin.eval .mul (s.reg 70) (s.reg 71)))
      (s.mem (s.reg 68))))).mem = _
    rw [H.dst,H.mulPtr,H.size,H.scalar,H.src,hc]
    simp only [enc,wAdd,wMul]
    have ht := T a c
    unfold address at ht
    rw [ht]
    rfl

theorem norm_exec {x out times : ℕ} {a : F} {xs : List F}
    (H : NormArgs e s x out xs.length times a)
    (R : NormRoom b q x out xs.length times)
    (T : Table e (·*·) s times) (X : Cells e s x xs) :
    ∃ t, Exec normalize s (1+11*xs.length) t ∧ Row.Frame s t out xs.length ∧
      Cells e t out (xs.map (a*·)) := by
  induction xs generalizing s x out with
  | nil => exact ⟨s,.stop H.rem,fun _ _ => rfl,trivial⟩
  | cons c cs ih =>
    let u := execute normBody s
    obtain ⟨G,hu⟩ := normStep H R T X.1
    have h : out < 2^b := by have := R.dstFit; simp at this; omega
    have hf : Row.Frame s u out 1 := by
      intro p hP
      rw [hu,State.write_ne]
      intro eq
      rw [eq,word_exact h] at hP
      omega
    have hy : u.mem (word b out) = enc e b (a*c) := by rw [hu,State.write_eq]
    have hx : Cells e u (x+1) cs := by
      apply ElimRAM.cells_frame e _ X.2
      intro i hi
      apply hf
      have hsrc := R.srcFit
      have ha := R.srcApart
      rw [List.length_cons] at hsrc ha
      rw [word_exact (by omega)]
      omega
    have ht := ElimRAM.preserves_table e (·*·) R.mulFit (d:=1)
      (hne:=by have := R.mulApart; simp at this; omega) hf T
    obtain ⟨t,run,frame,cells⟩ := ih G R.next ht hx
    refine ⟨t,?_,fun z hz => (frame z (by simp at hz; omega)).trans (hf z (by simp at hz; omega)),?_⟩
    · rw [show 1+11*(c::cs).length = 1+normBody.length+1+(1+11*cs.length) by
        simp only [normBody,List.length_cons,List.length_nil]; omega]
      exact .more (H.rem ▸ wNonzero R.countFit (by simp)) (block_exec _ _) run
    · exact ⟨(frame (word b out) (Or.inl (by rw [word_exact h];omega))).trans hy,cells⟩


theorem scan_saves (z : Reg) (hz : z < 68 ∨ 77 < z ∨ z = 69 ∨ z = 70 ∨ z = 71 ∨ z = 75) :
    Rows.saves z scan = true := by
  have hn (d : Reg) (h : d = 68 ∨ 72 ≤ d.val) (h' : d.val ≤ 77) (other : d ≠ 75) :
      z ≠ d := by
    intro he; subst z
    simp only [Fin.lt_def] at hz
    rcases h with k|k
    · subst d; rcases hz with hz|hz|hz|hz|hz|hz <;> contradiction
    · rcases hz with hz|hz|hz|hz|hz|hz
      · omega
      · omega
      all_goals first | exact other hz | (subst d; omega)
  simp [scan,scanStep,probe,next,found,block,Rows.saves,Rows.silent,
    hn 68 (by decide) (by decide) (by decide),hn 72 (by decide) (by decide) (by decide),
    hn 73 (by decide) (by decide) (by decide),hn 74 (by decide) (by decide) (by decide),
    hn 76 (by decide) (by decide) (by decide),hn 77 (by decide) (by decide) (by decide)]

theorem normalize_saves (z : Reg)
    (hz : z.val < 68 ∨ 76 < z.val ∨ z = 70 ∨ z = 71 ∨ z = 72 ∨ z = 74) :
    Rows.saves z normalize = true := by
  have hn (d : Reg) (h : d = 68 ∨ d = 69 ∨ d = 73 ∨ d = 75 ∨ d = 76) : z ≠ d := by
    intro eq; subst z
    rcases h with h|h|h|h|h <;> subst d <;> contradiction
  simp [normalize,normBody,block,Rows.saves,Rows.silent,
    hn 68 (by decide),hn 69 (by decide),hn 73 (by decide),hn 75 (by decide),hn 76 (by decide)]

theorem saves (e : F ≃ Fin q) (z : Reg) (hz : z.val < 66 ∨ 77 < z.val) :
    Rows.saves z (code e) = true := by
  have hn (d : Reg) (h : 66 ≤ d.val) (h' : d.val ≤ 77) : z ≠ d := by
    intro eq; subst z; omega
  simp [code,start,finish,normStart,publish,block,Rows.saves,Rows.silent,
    scan_saves z (by simp only [Fin.lt_def]; omega),
    normalize_saves z (by omega),hn 66 (by decide) (by decide),hn 67 (by decide) (by decide),
    hn 68 (by decide) (by decide),hn 69 (by decide) (by decide),hn 70 (by decide) (by decide),
    hn 71 (by decide) (by decide),hn 72 (by decide) (by decide),hn 73 (by decide) (by decide),
    hn 74 (by decide) (by decide)]

def Frame (s t : State b) (out index d : ℕ) : Prop :=
  ∀ z : Word b, (z.val < out ∨ out+d ≤ z.val) → z.val ≠ index → t.mem z = s.mem z

inductive Outcome (e : F ≃ Fin q) (s t : State b) (out index : ℕ) (xs : List F) : Prop
  | miss (hz : ∀ i : Fin xs.length, xs[i.val] = 0)
      (flag : t.reg 74 = word b 0) (unchanged : t.mem = s.mem)
  | hit (i : Fin xs.length) (nonzero : xs[i.val] ≠ 0)
      (zeros : ∀ j : Fin xs.length, j.val < i.val → xs[j.val]=0)
      (flag : t.reg 74 = word b 1)
      (pivot : t.reg 72 = word b i.val)
      (stored : t.mem (word b index) = word b i.val)
      (row : Cells e t out (xs.map (xs[i.val]⁻¹ * ·)))

theorem bill (d : ℕ) : 20*d+17 ≤ 20*(d+1) := by omega

theorem line (e : F ≃ Fin q) {x out index times inv : ℕ} {xs : List F}
    (A : Args s x out index xs.length times inv) (R : Room b q x out index xs.length times inv)
    (X : Cells e s x xs) (T : Table e (·*·) s times)
    (I : WMI.PivotCache.Append.Inverses e s inv) :
    ∃ t ticks, Exec (code e) s ticks t ∧ ticks ≤ 20*xs.length+17 ∧
      Frame s t out index xs.length ∧ Outcome e s t out index xs := by
  let u := execute (start e) s
  have init : ScanArgs e u x 0 xs.length := ⟨A.src,rfl,A.count,rfl,rfl,rfl⟩
  obtain ⟨v,k,run,charge,mem,outcome⟩ := scan_exec init (Cells.congr (s:=s) (t:=u) rfl X)
    R.countFit R.qFit R.oneFit
  have M : v.mem = s.mem := mem
  have keep (z : Reg) (h : z.val < 68 ∨ z = 70) : v.reg z = u.reg z :=
    Rows.saved run z (scan_saves z (by
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have startRun : Exec (block (start e)) s 7 u := block_exec _ _
  cases outcome with
  | miss hz f =>
    exact ⟨v,_,.seq startRun (.seq run (.no f .skip)),by omega,fun z _ _ => congrFun M z,.miss hz f M⟩
  | hit i hz zeros f p val =>
    let w := execute normStart v
    have ai : w.reg 71 = enc e b xs[i.val]⁻¹ := by
      change v.mem (Bin.eval .add (v.reg 65) (v.reg 76)) = _
      rw [keep 65 (by decide),show u.reg 65 = s.reg 65 from rfl,A.invPtr,val,M]
      simp only [enc,wAdd]
      exact I _
    have nr : NormArgs e w x out xs.length times xs[i.val]⁻¹ := by
      exact ⟨(keep 60 (by decide)).trans A.src,(keep 61 (by decide)).trans A.dst,
        (keep 63 (by decide)).trans A.count,(keep 64 (by decide)).trans A.mulPtr,ai,
        keep 70 (by decide),(keep 67 (by decide)).trans rfl⟩
    have T' : Table e (·*·) w times := by
      intro a b
      exact (congrFun M _).trans (T a b)
    obtain ⟨y,ny,frame,row⟩ := norm_exec nr R.norm T' (Cells.congr (s:=s) (t:=w) M.symm X)
    let z := execute publish y
    have addr : y.reg 62 = word b index := by
      rw [Rows.saved ny _ (normalize_saves _ (by decide))]
      exact (keep 62 (by decide)).trans A.index
    have idx : y.reg 72 = word b i.val := by
      rw [Rows.saved ny _ (normalize_saves _ (by decide))]
      change v.reg 72 = _
      simpa using p
    have flag : z.reg 74 = word b 1 := by
      change y.reg 74 = _
      rw [Rows.saved ny _ (normalize_saves _ (by decide))]
      exact f
    have zm : z.mem = (y.write (word b index) (word b i.val)).mem := by
      change (y.write (y.reg 62) (y.reg 72)).mem = _
      rw [addr,idx]
    have execFinish : Exec finish v (5+((1+11*xs.length)+1)) z :=
      .seq (block_exec _ _) (.seq ny (block_exec _ _))
    have yes : v.reg 74 ≠ word b 0 := by rw [f]; exact wNonzero R.oneFit (by decide)
    refine ⟨z,_,.seq startRun (.seq run (.yes yes execFinish)),by omega,?_,
      .hit i hz zeros flag idx (by rw [zm,State.write_eq]) ?_⟩
    · intro a range neq
      rw [zm,State.write_ne _ _ (fun eq => neq (by rw [eq,word_exact R.idxFit]))]
      exact (frame a range).trans (congrFun M a)
    · apply ElimRAM.cells_frame e _ row
      intro j hj
      rw [List.length_map] at hj
      rw [zm,State.write_ne]
      intro eq
      have h := congrArg Fin.val eq
      have hs := R.dstFit
      have hi := R.idxFit
      have hp := R.idxApart
      rw [word_exact (by omega),word_exact hi] at h
      omega

theorem compiled (e : F ≃ Fin q) {x out index times inv : ℕ} {xs : List F}
    (A : Args s x out index xs.length times inv) (R : Room b q x out index xs.length times inv)
    (X : Cells e s x xs) (T : Table e (·*·) s times)
    (I : WMI.PivotCache.Append.Inverses e s inv) (hpc : (code e).span < 2^b) :
    ∃ t ticks, RAM.run (compile (code e)) (ticks+1) (word b 0) s = some t ∧
      ticks+1 ≤ 20*xs.length+18 ∧ Frame s t out index xs.length ∧ Outcome e s t out index xs := by
  obtain ⟨t,k,run,charge,frame,result⟩ := line e A R X T I
  exact ⟨t,k,run.run_compile hpc,by omega,frame,result⟩

end WMI.TensorPrune.ElimCommit
