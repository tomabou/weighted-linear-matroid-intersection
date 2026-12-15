import WMI.PivotMove
import WMI.SearchExecute

/-!
# A scalar Word-RAM driver for the live root array

Basis labels start at register 100 (r in register 102), as in
PivotCache.Labels.  Endpoint priority is cell 1 of the corresponding
eight-word label record, as in Adjust. Ordinary tags occupy [0,n).
The scan reads the basis only at indices in [lo,r). For each singleton
it writes the slot index, label tag and low-region bit, in scan order.
It also computes the affine clock shift without reading the old prefix.
All results are proved for the fixed command, not an unrolled script.
-/
namespace WMI.Search.SeedRAM
open WMI.RAM

structure Job where
  labels : ℕ
  keys : ℕ
  out : ℕ
  r : ℕ
  n : ℕ
  lo : ℕ
  cut : ℕ
  deficit : ℕ
  top : ℕ

structure Fit (b : ℕ) (p : Job) : Prop where
  inside : p.lo ≤ p.r
  labelArea : p.labels + p.r ≤ p.out
  keyArea : p.keys + 8*(p.n+p.r) ≤ p.out
  cap : p.out + 3*p.r < 2^b
  cut : p.cut < 2^b
  clock : p.top + 3*p.r < 2^b
  one : 1 < 2^b

variable {b : ℕ} {p : Job} {s t : State b} {i j k : ℕ}

structure Args (s : State b) (p : Job) : Prop where
  labels : s.reg 100 = word b p.labels
  rows : s.reg 102 = word b p.r
  limit : s.reg 140 = word b p.n
  low : s.reg 141 = word b p.lo
  dest : s.reg 142 = word b p.out
  deficit : s.reg 143 = word b p.deficit
  top : s.reg 144 = word b p.top
  keys : s.reg 145 = word b p.keys
  cut : s.reg 146 = word b p.cut

def flag (b i n : ℕ) := word b (if i < n then 1 else 0)

structure Ready (s : State b) (p : Job) (i j : ℕ) : Prop extends Args s p where
  scan : s.reg 150 = word b i
  one : s.reg 151 = word b 1
  count : s.reg 152 = word b j
  ptr : s.reg 153 = word b (p.out+3*j)
  step : s.reg 154 = word b 8
  loop : s.reg 155 = flag b i p.r

def setup : List Op :=
  [.mov 150 141,.lit 151 1,.lit 152 0,.mov 153 142,.lit 154 8,.alu .lt 155 150 102]
def probe : List Op :=
  [.alu .add 156 100 150,.load 157 156,.alu .lt 158 157 140]
def emit : List Op :=
  [.alu .mul 159 157 154,.alu .add 159 145 159,.alu .add 159 159 151,
   .load 159 159,.alu .add 159 159 159,.alu .add 159 159 151,.alu .lt 159 159 146,
   .store 153 150,.alu .add 153 153 151,.store 153 157,.alu .add 153 153 151,
   .store 153 159,.alu .add 153 153 151,.alu .add 152 152 151]
def advance : List Op :=
  [.alu .add 150 150 151,.alu .lt 155 150 102]
def body : Cmd :=
  .seq (block probe) (.seq (.branch 158 .skip (block emit)) (block advance))
def finish : List Op :=
  [.alu .sub 160 143 152,.lit 161 3,.alu .mul 160 161 160,.alu .add 160 144 160]
def code : Cmd :=
  .seq (block setup) (.seq (.loop 155 body) (block finish))

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.mul_mod]

private theorem lt {x y : ℕ} (hx : x < 2^b) (hy : y < 2^b) :
    Bin.eval .lt (word b x) (word b y) = flag b x y := by
  rw [Bin.eval,word_exact hx,word_exact hy]; rfl

private theorem nz (h : 1 < 2^b) : word b 1 ≠ word b 0 := by
  intro he
  have hv := congrArg Fin.val he
  rw [word_exact h,word_val,Nat.zero_mod] at hv
  contradiction

theorem Fit.width (h : Fit b p) : p.r < 2^b ∧ p.n+p.r < 2^b := by
  have := h.keyArea
  have := h.cap
  omega

theorem init (h : Fit b p) (g : Args s p) : Ready (execute setup s) p p.lo 0 := by
  refine ⟨⟨g.labels,g.rows,g.limit,g.low,g.dest,g.deficit,g.top,g.keys,g.cut⟩,
    g.low,rfl,rfl,g.dest,rfl,?_⟩
  change Bin.eval .lt (s.reg 141) (s.reg 102) = _
  rw [g.low,g.rows,lt (h.inside.trans_lt h.width.1) h.width.1]

structure Cell where
  tag : ℕ
  priority : ℕ

structure At (s : State b) (p : Job) (i : ℕ) (c : Cell) : Prop where
  width : c.tag < p.n+p.r
  read : s.mem (word b (p.labels+i)) = word b c.tag
  load : p.n ≤ c.tag →
    s.mem (word b (p.keys+8*c.tag+1)) = word b c.priority ∧ 2*c.priority+1 < 2^b

variable {c : Cell}

theorem inspect (h : Fit b p) (g : Ready s p i j) (a : At s p i c) :
    let t := execute probe s
    Ready t p i j ∧ t.mem = s.mem ∧ t.reg 157 = word b c.tag ∧
    t.reg 158 = flag b c.tag p.n := by
  intro t
  have hg : t.reg 157 = word b c.tag := by
    change s.mem (Bin.eval .add (s.reg 100) (s.reg 150)) = _
    rw [g.labels,g.scan,add,a.read]
  refine ⟨⟨⟨g.labels,g.rows,g.limit,g.low,g.dest,g.deficit,g.top,g.keys,g.cut⟩,
    g.scan,g.one,g.count,g.ptr,g.step,g.loop⟩,rfl,hg,?_⟩
  change Bin.eval .lt (t.reg 157) (s.reg 140) = _
  rw [hg,g.limit,lt (a.width.trans h.width.2) ((Nat.le_add_right _ _).trans_lt h.width.2)]

theorem bump (h : Fit b p) (g : Ready s p i j) (hi : i < p.r) :
    Ready (execute advance s) p (i+1) j := by
  have hi' : (execute advance s).reg 150 = word b (i+1) := by
    change Bin.eval .add (s.reg 150) (s.reg 151) = _
    rw [g.scan,g.one,add]
  refine ⟨⟨g.labels,g.rows,g.limit,g.low,g.dest,g.deficit,g.top,g.keys,g.cut⟩,
    hi',g.one,g.count,g.ptr,g.step,?_⟩
  change Bin.eval .lt ((execute advance s).reg 150) (s.reg 102) = _
  rw [hi',g.rows,lt (show i+1 < 2^b from Nat.lt_of_le_of_lt hi h.width.1) h.width.1]

def make (i cut : ℕ) (c : Cell) : Seed :=
  let v := Node.source false c.tag
  (i, if cut ≤ 2*c.priority+1 then .inl v else .inr v)

def Record (s : State b) (dst : ℕ) (x : Seed) : Prop :=
  ∃ g, Stack.forget x.2 = .source false g ∧
    (s.mem (word b dst)).val = x.1 ∧ (s.mem (word b (dst+1))).val = g ∧
    (s.mem (word b (dst+2))).val = x.2.isRight.toNat

def Frame (s t : State b) (dst k : ℕ) : Prop :=
  ∀ z : Word b, z.val < dst ∨ dst + 3*k ≤ z.val → t.mem z = s.mem z

theorem write (h : Fit b p) (g : Ready s p i j) (a : At s p i c)
    (hi : i < p.r) (hj : j < p.r) (tag : s.reg 157 = word b c.tag) (root : p.n ≤ c.tag) :
    let t := execute emit s
    Ready t p i (j+1) ∧ Record t (p.out+3*j) (make i p.cut c) ∧ Frame s t (p.out+3*j) 1 := by
  intro t
  let dst := p.out+3*j
  let bit := flag b (2*c.priority+1) p.cut
  have span : dst + 2 < 2^b := by unfold dst; have := h.cap; omega
  have he : t.reg 159 = bit := by
    let q := s.mem (Bin.eval .add (Bin.eval .add (s.reg 145)
      (Bin.eval .mul (s.reg 157) (s.reg 154))) (s.reg 151))
    have hh : q = word b c.priority := by
      unfold q
      rw [g.keys,tag,g.step,g.one,mul,Nat.mul_comm c.tag,add,add,(a.load root).1]
    change Bin.eval .lt (Bin.eval .add (Bin.eval .add q q) (s.reg 151)) (s.reg 146) = _
    rw [hh,g.one,g.cut,add,add,← two_mul,lt (a.load root).2 h.cut]
  have mem : t.mem =
      (((s.write (word b dst) (word b i)).write (word b (dst+1)) (word b c.tag)).write
        (word b (dst+2)) bit).mem := by
    let q := Bin.eval .add (s.reg 153) (s.reg 151)
    change (((s.write (s.reg 153) (s.reg 150)).write q (s.reg 157)).write
      (Bin.eval .add q (s.reg 151)) (t.reg 159)).mem = _
    have hq : q = word b (dst+1) := by unfold q; rw [g.ptr,g.one,add]
    rw [hq,g.ptr,g.scan,tag,g.one,add,he]
  refine ⟨⟨⟨g.labels,g.rows,g.limit,g.low,g.dest,g.deficit,g.top,g.keys,g.cut⟩,
    g.scan,g.one,?_,?_,g.step,g.loop⟩,?_,?_⟩
  · change Bin.eval .add (s.reg 152) (s.reg 151) = _
    rw [g.count,g.one,add]
  · change Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 153) (s.reg 151))
      (s.reg 151)) (s.reg 151) = _
    rw [g.ptr,g.one,add,add,add]
    congr 1
  · have ne (x y : ℕ) (hx : x < 2^b) (hy : y < 2^b) (hlt : x < y) :
        word b x ≠ word b y := by
      intro e
      have hh := congrArg Fin.val e
      rw [word_exact hx,word_exact hy] at hh
      omega
    refine ⟨c.tag,by unfold make; simp only; split <;> rfl,?_,?_,?_⟩
    · change (t.mem (word b dst)).val = i
      rw [mem,State.write_ne _ _ (ne _ _ (by omega) span (by omega)),
        State.write_ne _ _ (ne _ _ (by omega) (by omega) (by omega)),State.write_eq,
        word_exact (hi.trans h.width.1)]
    · change (t.mem (word b (dst+1))).val = _
      rw [mem,State.write_ne _ _ (ne _ _ (by omega) span (by omega)),State.write_eq,
        word_exact (a.width.trans h.width.2)]
    · change (t.mem (word b (dst+2))).val = _
      rw [mem,State.write_eq]
      by_cases hl : p.cut ≤ 2*c.priority+1
      · simp [bit,flag,make,hl,not_lt_of_ge hl]
      · rw [show bit = word b 1 by simp [bit,flag,lt_of_not_ge hl],word_exact h.one]
        simp [make,hl]
  · intro z hz
    have ne (d : ℕ) (hd : d < 3) : z ≠ word b (dst+d) := by
      intro e
      rw [e,word_exact (by omega)] at hz
      unfold dst at *
      omega
    rw [mem,State.write_ne _ _ (ne 2 (by decide)),State.write_ne _ _ (ne 1 (by decide)),
      State.write_ne _ _ (show z ≠ word b dst from ne 0 (by decide))]

