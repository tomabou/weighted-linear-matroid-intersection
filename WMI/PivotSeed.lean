import WMI.PivotMirrorBoot
import WMI.SearchSeedCold
import WMI.CostView

/-!
# Materialize both initial GX dictionaries on the scalar Word-RAM

Permanent labels occur in the order original columns, identity columns,
singleton copies. The source is the ordinary boot image; the result has
two contiguous blocks with exactly the same permanent numbering.
-/
namespace WMI.PivotCache.Seed
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.Search.SeedRAM.ColdStart
variable {F : Type} [Field F] {b q r n d i j k : ℕ} {a : Problem F r n}
  {s t z : State b} {e : F ≃ Fin q}

abbrev cols (r n : ℕ) := r+(n+r)
abbrev Label (r n : ℕ) := (Fin n ⊕ Fin r) ⊕ Fin r

def first (r n : ℕ) := Slots.base r n+13*r
def second (r n : ℕ) := first r n+r*cols r n
def limit (r n : ℕ) := second r n+r*cols r n

noncomputable def index (r n : ℕ) : Label r n ≃ Fin (cols r n) :=
  Equiv.ofBijective (fun j => ⟨Boot.idx j,by have := Boot.idx_lt j; unfold cols; omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Boot.idx_injective (congrArg Fin.val h),by simp [Label,cols]; omega⟩)

theorem idx (j : Fin (cols r n)) : Boot.idx ((index r n).symm j) = j.val :=
  congrArg Fin.val ((index r n).apply_symm_apply j)

noncomputable def initial (ha : a.admissible d) (side : Bool) : Cache F r (cols r n) :=
  ⟨(if side then (Boot.first ha).initial.A₁ else
      (Boot.first ha).initial.A₀).submatrix id (index r n).symm,[]⟩

def loc (i j : ℕ) (r n : ℕ) := i*cols r n+j

structure Pair (e : F ≃ Fin q) (ha : a.admissible d) (z s : State b) (k : ℕ) : Prop where
  frame : ∀ x : Word b, x.val < first r n ∨ limit r n ≤ x.val → s.mem x = z.mem x
  valid : Boot.Raw s e a d
  read : ∀ (i : Fin r) (j : Fin (cols r n)), loc i.val j.val r n < k →
    s.mem (word b (first r n + loc i.val j.val r n)) = Word.enc e b ((initial ha false).base i j) ∧
    s.mem (word b (second r n + loc i.val j.val r n)) = Word.enc e b ((initial ha true).base i j)

structure Cursor (s : State b) (i j r n : ℕ) : Prop where
  row : s.reg 209 = word b i
  col : s.reg 210 = word b j
  width : s.reg 91 = word b (cols r n)
  rows : s.reg 92 = word b (r-i)
  todo : s.reg 93 = word b (cols r n-j)
  one : s.reg 94 = word b 1
  lhs : s.reg 95 = word b (first r n+loc i j r n)
  rhs : s.reg 96 = word b (second r n+loc i j r n)

def tick : List Op :=
  [.store 95 212,.store 96 213,.alu .add 95 95 94,.alu .add 96 96 94,
   .alu .add 210 210 94,.alu .sub 93 93 94]
def cell (e : F ≃ Fin q) := Cmd.seq (View.code e) (block tick)
def advance : List Op :=
  [.lit 210 0,.mov 93 91,.alu .add 209 209 94,.alu .sub 92 92 94]
def row (e : F ≃ Fin q) := Cmd.seq (.loop 93 (cell e)) (block advance)

/-- Calculate addresses from the cold header, not from external pointers. -/
def start : List Op := Cold.boot ++
  [.lit 209 0,.lit 210 0,.lit 94 1,.mov 92 203,.alu .add 91 204 203,
   .lit 95 11,.alu .mul 95 95 91,.alu .add 95 207 95,
   .lit 96 13,.alu .mul 96 96 203,.alu .add 95 95 96,
   .alu .add 91 203 91,.mov 93 91,.alu .mul 96 203 91,.alu .add 96 95 96]
def code (e : F ≃ Fin q) := Cmd.seq (block start) (.loop 92 (row e))

theorem space (hr : 0 < r) (hf : limit r n < 2^b) :
    Slots.base r n + 10*r < 2^b ∧ r < 2^b ∧ cols r n < 2^b ∧ Cold.scratch r n < 2^b := by
  unfold limit second first Slots.base at *
  unfold cols
  omega

omit [Field F] in
theorem openCursor (raw : Boot.Raw s e a d) (hr : 0 < r) (hf : limit r n < 2^b) :
    Cursor (execute start s) 0 0 r n := by
  let t := execute start s
  have hs := (space hr hf).2.2.2
  have hh : 1 < Cold.scratch r n := by unfold Cold.scratch Cold.right Cold.left; omega
  have h₀ : s.mem (word b 0) = word b r := by
    rw [raw.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(Cold.header e a).1]
    rfl
  have h₁ : s.mem (word b 1) = word b n := by
    rw [raw.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 1 < 2^b),(Cold.header e a).2]
    rfl
  have hw : Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)) = word b (n+r) := by
    rw [h₀,h₁,wAdd]
  have hx : t.reg 207 = word b (Cold.scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))) = _
    rw [h₀,h₁,wMul,wAdd,wAdd,wAdd]; rfl
  have hl : t.reg 95 = word b (first r n) := by
    change Bin.eval .add (Bin.eval .add (t.reg 207)
      (Bin.eval .mul (word b 11) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)))))
      (Bin.eval .mul (word b 13) (s.mem (word b 0))) = _
    rw [hx,hw,h₀,wMul,wMul,wAdd,wAdd]; rfl
  have hn : t.reg 91 = word b (cols r n) := by
    change Bin.eval .add (s.mem (word b 0)) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0))) = _
    rw [hw,h₀,wAdd]
  refine ⟨rfl,rfl,hn,h₀,hn,rfl,?_,?_⟩
  · simpa only [loc,Nat.zero_mul,Nat.add_zero] using hl
  · change Bin.eval .add (t.reg 95) (Bin.eval .mul (s.mem (word b 0)) (t.reg 91)) = _
    rw [hl,hn,h₀,wMul,wAdd]
    simp only [loc,Nat.zero_mul,Nat.add_zero,second]

theorem Cursor.read (c : Cursor s i j r n)
    (ex : Exec (View.code e) s k t) : Cursor t i j r n := by
  constructor
  all_goals rw [Rows.saved ex _ rfl]
  exact c.row
  exact c.col
  exact c.width
  exact c.rows
  exact c.todo
  exact c.one
  exact c.lhs
  exact c.rhs

theorem Cursor.next (c : Cursor s i j r n) (hj : j < cols r n)
    (hf : cols r n < 2^b) : Cursor (execute tick s) i (j+1) r n := by
  refine ⟨c.row,?_,c.width,c.rows,?_,c.one,?_,?_⟩
  · change Bin.eval .add (s.reg 210) (s.reg 94) = _
    rw [c.col,c.one,wAdd]
  · change Bin.eval .sub (s.reg 93) (s.reg 94) = _
    rw [c.todo,c.one,wSub (by omega) (by omega),Nat.sub_sub]
  · change Bin.eval .add (s.reg 95) (s.reg 94) = _
    rw [c.lhs,c.one,wAdd]; congr 1
  · change Bin.eval .add (s.reg 96) (s.reg 94) = _
    rw [c.rhs,c.one,wAdd]; congr 1

theorem Cursor.down (c : Cursor s i (cols r n) r n) (hi : i < r)
    (hf : r < 2^b) : Cursor (execute advance s) (i+1) 0 r n := by
  refine ⟨?_,rfl,c.width,?_,c.width,c.one,?_,?_⟩
  · change Bin.eval .add (s.reg 209) (s.reg 94) = _
    rw [c.row,c.one,wAdd]
  · change Bin.eval .sub (s.reg 92) (s.reg 94) = _
    rw [c.rows,c.one,wSub (by omega) (by omega),Nat.sub_sub]
  · change s.reg 95 = _
    rw [c.lhs]; congr 1; simp only [loc,Nat.succ_mul,Nat.add_zero]
  · change s.reg 96 = _
    rw [c.rhs]; congr 1; simp only [loc,Nat.succ_mul,Nat.add_zero]

variable {ha : a.admissible d}

theorem store (c : Cursor s i j r n) (x : Word b) :
    (execute tick s).mem x =
      if x = word b (second r n + loc i j r n) then s.reg 213 else
      if x = word b (first r n + loc i j r n) then s.reg 212 else s.mem x := by
  change (if x = s.reg 96 then s.reg 213 else if x = s.reg 95 then s.reg 212 else s.mem x) = _
  rw [c.rhs,c.lhs]

theorem Pair.next (p : Pair e ha z s (loc i j r n)) (c : Cursor s i j r n)
    (hi : i < r) (hj : j < cols r n) (hf : limit r n < 2^b) (hq : q ≤ 2^b) :
    ∃ t k, Exec (cell e) s k t ∧ k ≤ 26 ∧ Cursor t i (j+1) r n ∧
      Pair e ha z t (loc i (j+1) r n) := by
  let x : Fin r := ⟨i,hi⟩
  let y : Fin (cols r n) := ⟨j,hj⟩
  obtain ⟨hs,_,hw,hh⟩ := space ha.1 hf
  have im := Boot.image ha p.valid hh hq
  have hy : s.reg 210 = word b (Boot.idx ((index r n).symm y)) := by rw [idx]; exact c.col
  obtain ⟨k,v,he,hk,hm,hl,hr⟩ := View.access (i:=x) ha im hs hq c.row hy
  have cl := c.read he
  have h₀ : loc i j r n < r*cols r n := by
    have h := Nat.mul_le_mul_right (cols r n) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    unfold loc; omega
  have h₁ : first r n + loc i j r n < second r n := Nat.add_lt_add_left h₀ _
  have h₂ : second r n + loc i j r n < limit r n := Nat.add_lt_add_left h₀ _
  have h₃ := word_exact (h₁.trans ((Nat.le_add_right _ _).trans_lt (h₂.trans hf)))
  have h₄ := word_exact (h₂.trans hf)
  have keep (w : Word b) (h : w.val ≠ first r n + loc i j r n)
      (h' : w.val ≠ second r n + loc i j r n) : (execute tick v).mem w = s.mem w := by
    rw [store cl, ite_eq_right (show w ≠ word b (second r n + loc i j r n) by
      intro heq; rw [heq,h₄] at h'; contradiction), ite_eq_right (show
      w ≠ word b (first r n + loc i j r n) by intro heq; rw [heq,h₃] at h; contradiction), hm]
  refine ⟨_,k+6,.seq he (block_exec _ _),by omega,cl.next hj hw,?_,?_,?_⟩
  · intro w hz
    exact (keep w (by omega) (by omega)).trans (p.frame w hz)
  · apply retain p.valid hs
    intro w hz
    have : Slots.base r n+10*r ≤ first r n := by unfold first; omega
    exact keep w (by omega) (by omega)
  · intro m l hml
    have hgo : loc m.val l.val r n ≤ loc i j r n := by unfold loc at *; omega
    rcases lt_or_eq_of_le hgo with h|h
    · have hl := word_exact (b:=b) (show first r n+loc m.val l.val r n < 2^b by omega)
      have hr := word_exact (b:=b) (show second r n+loc m.val l.val r n < 2^b by omega)
      rw [keep _ (by rw [hl];omega) (by rw [hl];omega),
        keep _ (by rw [hr];omega) (by rw [hr];omega)]
      exact p.read m l h
    · obtain ⟨hmi,hlj⟩ := Address.digit_inj l.isLt hj h
      have hm : m=x := Fin.ext hmi
      have hlj' : l=y := Fin.ext hlj
      rw [hm,hlj']
      have hn : word b (first r n + loc i j r n) ≠ word b (second r n + loc i j r n) := by
        intro eq
        have u := congrArg Fin.val eq
        rw [h₃,h₄] at u; omega
      change (execute tick v).mem (word b (first r n+loc i j r n)) =
        Word.enc e b ((Boot.first ha).initial.A₀ x ((index r n).symm y)) ∧
        (execute tick v).mem (word b (second r n+loc i j r n)) =
        Word.enc e b ((Boot.first ha).initial.A₁ x ((index r n).symm y))
      rw [store cl,store cl,ite_eq_right hn,ite_eq_left rfl,ite_eq_left rfl]
      exact ⟨Fin.ext (hl.trans (word_exact ((e _).isLt.trans_le hq)).symm),
        Fin.ext (hr.trans (word_exact ((e _).isLt.trans_le hq)).symm)⟩

theorem Pair.line (p : Pair e ha z s (loc i j r n)) (c : Cursor s i j r n)
    (hi : i < r) (hrem : j+k = cols r n) (hf : limit r n < 2^b) (hq : q ≤ 2^b) :
    ∃ t a, Exec (.loop 93 (cell e)) s a t ∧ a ≤ 28*k+1 ∧
      Cursor t i (cols r n) r n ∧ Pair e ha z t (loc i (cols r n) r n) := by
  induction k generalizing j s with
  | zero =>
    rw [Nat.add_zero] at hrem
    subst j
    exact ⟨s,1,.stop (by rw [c.todo,Nat.sub_self]),by omega,c,p⟩
  | succ k ih =>
    have hh := (space ha.1 hf).2.2.1
    have nz : s.reg 93 ≠ word b 0 := by rw [c.todo]; exact wNonzero (by omega) (by omega)
    obtain ⟨v,f,hv,hl,cv,pv⟩ := p.next c hi (by omega) hf hq
    obtain ⟨t,g,ht,hg,ct,pt⟩ := ih pv cv (by omega)
    exact ⟨t,_,.more nz hv ht,by omega,ct,pt⟩

theorem Pair.grid (p : Pair e ha z s (i*cols r n)) (c : Cursor s i 0 r n)
    (hrem : i+k = r) (hf : limit r n < 2^b) (hq : q ≤ 2^b) :
    ∃ t a, Exec (.loop 92 (row e)) s a t ∧ a ≤ (28*cols r n+7)*k+1 ∧
      Cursor t r 0 r n ∧ Pair e ha z t (r*cols r n) := by
  induction k generalizing i s with
  | zero =>
    rw [Nat.add_zero] at hrem
    subst i
    exact ⟨s,1,.stop (by rw [c.rows,Nat.sub_self]),by omega,c,p⟩
  | succ k ih =>
    have hh := (space ha.1 hf).2.1
    have nz : s.reg 92 ≠ word b 0 := by rw [c.rows]; exact wNonzero (by omega) (by omega)
    obtain ⟨v,f,hv,hl,cv,pv⟩ := Pair.line (j:=0) p c (by omega)
      (Nat.zero_add (cols r n)) hf hq
    have pp : Pair e ha z (execute advance v) ((i+1)*cols r n) := by
      rw [Nat.succ_mul]
      exact ⟨pv.frame,retain pv.valid (space ha.1 hf).1 (fun _ _ => rfl),pv.read⟩
    obtain ⟨t,g,ht,hg,ct,pt⟩ := ih pp (cv.down (by omega) hh) (by omega)
    have hrow : Exec (row e) s (f+4) (execute advance v) := .seq hv (block_exec _ _)
    exact ⟨t,_,.more nz hrow ht,by rw [Nat.mul_succ]; omega,ct,pt⟩

theorem Pair.complete (p : Pair e ha z s (r*cols r n)) (side : Bool)
    (i : Fin r) (j : Fin (cols r n)) :
    s.mem (word b ((if side then second r n else first r n) + i.val*cols r n + j.val)) =
      Word.enc e b ((initial ha side).base i j) := by
  have h := Nat.mul_le_mul_right (cols r n) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have read := p.read i j (by unfold loc;omega)
  rw [Nat.add_assoc]
  cases side
  · exact read.1
  · exact read.2

theorem execution (ha : a.admissible d) (raw : Boot.Raw s e a d)
    (hf : limit r n < 2^b) (hq : q ≤ 2^b) :
    ∃ t k, Exec (code e) s k t ∧ k ≤ 116*(r*n) ∧
      Cursor t r 0 r n ∧ Pair e ha s t (r*cols r n) := by
  have hr := ha.1
  have hn := ha.2.1
  have pp : Pair e ha s (execute start s) (0*cols r n) := by
    refine ⟨fun _ _ => rfl,?_,?_⟩
    · exact retain raw (space hr hf).1 (fun _ _ => rfl)
    · intro i j h; omega
  obtain ⟨t,k,ht,hk,ct,pt⟩ := pp.grid (openCursor raw hr hf) (Nat.zero_add r) hf hq
  refine ⟨t,24+k,.seq (block_exec _ _) ht,?_,ct,pt⟩
  have hw : cols r n ≤ 3*n := by unfold cols; omega
  have hn' : 0 < n := hr.trans_le hn
  have h₀ : r ≤ r*n := by simpa using Nat.mul_le_mul_left r hn'
  have h₁ := Nat.mul_le_mul_left 28 (Nat.mul_le_mul_right r hw)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (cols r n) r] at hk
  rw [Nat.mul_comm _ r,Nat.mul_comm (3*n) r,
    show r*(3*n) = 3*(r*n) by ring] at h₁
  omega

theorem limit_le (hr : 0 < r) (hn : r ≤ n) (d : ℕ) :
    limit r n ≤ Cold.scratch r n + (n+2)^(d+6) := by
  have h₀ : 41 ≤ (n+2)^4 := (by decide : 41 ≤ 3^4).trans (Nat.pow_le_pow_left (by omega) _)
  have h₁ := Nat.mul_le_mul_right ((n+2)^2) h₀
  rw [← Nat.pow_add] at h₁
  have h₂ := h₁.trans (Nat.pow_le_pow_right (by omega) (by omega : 4+2 ≤ d+6))
  apply le_trans _ (Nat.add_le_add_left h₂ _)
  unfold limit second first Slots.base cols
  nlinarith [Nat.mul_le_mul_left n hn,Nat.mul_le_mul_right r hn]

def cold (e : F ≃ Fin q) (d : ℕ) := Cmd.seq (Boot.code d) (code e)

theorem from_input [DecidableEq F] (enc : F ≃ Fin q) (ha : a.admissible d) :
    let p := compile (cold enc d)
    let b := wordBits (Cold.factor p q d (d+6)) n
    let data := inputWords enc a
    legalCode b p ∧ data.length < 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
    ∃ (t : State b) (k : ℕ), RAM.run p k (word b 0) (Contract.initial data) = some t ∧
      k ≤ (17*d+366)*(r*n) ∧ Boot.Image t enc a d (Boot.first ha) ∧
      ∀ side i j, t.mem (word b ((if side then second r n else first r n) +
        i.val*cols r n + j.val)) = Word.enc enc b ((initial ha side).base i j) := by
  intro p b data
  have hr := ha.1
  have hn := ha.2.1
  obtain ⟨legal,len,hs,hv,hq⟩ := Cold.uniform enc a p d (d+6) hn ha.2.2.1
  have hf := (limit_le hr hn d).trans_lt hs
  obtain ⟨v,he,raw⟩ := Boot.execution enc hr hn ha.2.2.1 hs hv
  obtain ⟨t,k,ht,hk,_,P⟩ := execution ha raw hf hq.le
  have span : (cold enc d).span < 2^b := by
    have h := legal.1
    unfold p at h
    rw [compile_length] at h
    exact Nat.lt_of_succ_lt h
  have run := (Exec.seq he ht).run_compile span
  have vs := (Nat.le_add_right _ _).trans_lt hs
  refine ⟨legal,by rw [show data.length = _ from len];exact vs,hv,t,_,run,?_,
    Boot.image ha P.valid vs hq.le,P.complete⟩
  have hc := Boot.clocks_bound hr hn d
  have hu : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
  have hu' := Nat.mul_le_mul_left (17*d+250) hu
  rw [show 17*d+366 = (17*d+250)+116 by omega, Nat.add_mul]
  have : 0 < Boot.clocks r n d := by unfold Boot.clocks; omega
  omega

end WMI.PivotCache.Seed
