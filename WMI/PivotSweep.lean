import WMI.PivotLayout

/-!
# Actual dimension-independent commands to stage one scalar pivot

The caller supplies the entering label and leaving row from the accepted
path. The program obtains the reciprocal using the current live cache,
then visits all rows and all ordinary columns. It never reads an inactive
factor cell. On success it increments the active dimension exactly once.
This is scalar staging, not the packed or flush kernel.
-/
namespace WMI.PivotCache.Sweep

open WMI.RAM WMI.PivotCache.Word WMI.PivotCache.Layout
variable {F : Type} [Field F] {r n b q : Nat} {e : F ≃ Fin q}
  {C : Cache F r n} {i : Fin r} {j : Fin n} {s t : State b} {L : Region}

/-- Hardwired register convention shared by both loops. -/
structure Globals (e : F ≃ Fin q) (s : State b) (L : Region) (C : Cache F r n)
    (i : Fin r) (j : Fin n) : Prop where
  cap : s.reg 71 = word b L.cap
  cols : s.reg 74 = word b n
  ubase : s.reg 75 = word b L.u
  vbase : s.reg 76 = word b L.v
  base : s.reg 77 = word b L.a
  pivot : s.reg 78 = word b i.val
  invPtr : s.reg 80 = word b L.inv
  sub : s.reg 81 = word b L.sub
  zero : s.reg 82 = enc e b 0
  one : s.reg 83 = enc e b 1
  active : s.reg 85 = word b C.history.length
  litone : s.reg 87 = word b 1
  qsize : s.reg 88 = word b q
  mul : s.reg 89 = word b L.mul
  enter : s.reg 93 = word b j.val
  add : s.reg 94 = word b L.add
  rows : s.reg 95 = word b r

def Fixed (z : Reg) : Prop := z ≠ 72 ∧ z ≠ 73 ∧ z ≠ 84 ∧ z ≠ 86 ∧
  z ≠ 90 ∧ z ≠ 91 ∧ 70 < z.val ∧ z ≠ 79

theorem Globals.copy (h : Globals e s L C i j)
    (keep : ∀ z, Fixed z → t.reg z = s.reg z) : Globals e t L C i j := by
  constructor
  all_goals
    rw [keep _ (by unfold Fixed; decide)]
    first | exact h.cap | exact h.cols | exact h.ubase | exact h.vbase | exact h.base | exact h.pivot | exact h.invPtr | exact h.sub | exact h.zero | exact h.one | exact h.active | exact h.litone | exact h.qsize | exact h.mul | exact h.enter | exact h.add | exact h.rows

def setup (across : Bool) : List Op :=
  [.mov 62 85, .mov 64 88, .mov 65 94, .mov 66 89,
   .mov 72 (if across then 78 else 90), .mov 73 (if across then 90 else 93)]

def initInverse : List Op :=
  [.mov 62 85, .mov 64 88, .mov 65 94, .mov 66 89, .mov 72 78, .mov 73 93]

def increment : List Op := [.alu .add 90 90 87, .alu .sub 91 91 87]

def row : Cmd := .seq (block (setup false)) (.seq Append.rowAppend (block increment))
def col : Cmd := .seq (block (setup true)) (.seq Append.colAppend (block increment))

def start (across : Bool) : List Op := [.lit 90 0, .mov 91 (if across then 74 else 95)]

def first : Cmd := .seq (block initInverse) Append.inverse
def rows : Cmd := .seq (block (start false)) (.loop 91 row)
def cols : Cmd := .seq (block (start true)) (.loop 91 col)
def commit : List Op := [.alu .add 85 85 87]

def pivot : Cmd := .seq first (.seq rows (.seq cols (block commit)))

private theorem add (x y : Nat) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem dec {x : Nat} (h : x+1 < 2^b) (h1 : 1 < 2^b) :
    Bin.eval .sub (word b (x+1)) (word b 1) = word b x := by
  apply Fin.ext
  simp only [Bin.eval, word_exact h, word_exact h1, word_val]
  rw [show x+1+2^b-1 = x+2^b by omega, Nat.add_mod_right]

private theorem nonzero {x : Nat} (hs : 0 < x) (hf : x < 2^b) :
    word b x ≠ word b 0 := by
  intro h
  have h := congrArg Fin.val h
  rw [word_exact hf, word_exact (by omega : 0 < 2^b)] at h
  omega

private theorem setup_fixed (x : Bool) (z : Reg) (hz : Fixed z) :
    (execute (setup x) s).reg z = s.reg z := by
  obtain ⟨h72,h73,_,_,_,_,hbig⟩ := hz
  have dif (a : Reg) (h : a.val ≤ 70) : z ≠ a := by
    intro h'; subst z; omega
  simp only [setup,execute_cons,execute_nil,Op.exec,
    State.put_ne _ _ h72, State.put_ne _ _ h73,
    State.put_ne _ _ (dif _ (by decide : (62:Reg).val ≤ 70)),
    State.put_ne _ _ (dif _ (by decide : (64:Reg).val ≤ 70)),
    State.put_ne _ _ (dif _ (by decide : (65:Reg).val ≤ 70)),
    State.put_ne _ _ (dif _ (by decide : (66:Reg).val ≤ 70))]

private theorem init_fixed (z : Reg) (hz : Fixed z) :
    (execute initInverse s).reg z = s.reg z := by
  obtain ⟨h72,h73,_,_,_,_,hbig⟩ := hz
  have dif (a : Reg) (h : a.val ≤ 70) : z ≠ a := by
    intro h'; subst z; omega
  simp only [initInverse,execute_cons,execute_nil,Op.exec,
    State.put_ne _ _ h72, State.put_ne _ _ h73,
    State.put_ne _ _ (dif _ (by decide : (62:Reg).val ≤ 70)),
    State.put_ne _ _ (dif _ (by decide : (64:Reg).val ≤ 70)),
    State.put_ne _ _ (dif _ (by decide : (65:Reg).val ≤ 70)),
    State.put_ne _ _ (dif _ (by decide : (66:Reg).val ≤ 70))]

private theorem inc_fixed (z : Reg) (hz : Fixed z) :
    (execute increment s).reg z = s.reg z := by
  simp only [increment, execute_cons, execute_nil, Op.exec,
    State.put_ne _ _ hz.2.2.2.2.1, State.put_ne _ _ hz.2.2.2.2.2.1]

private theorem start_fixed (x : Bool) (z : Reg) (hz : Fixed z) :
    (execute (start x) s).reg z = s.reg z := by
  simp only [start, execute_cons, execute_nil, Op.exec,
    State.put_ne _ _ hz.2.2.2.2.1, State.put_ne _ _ hz.2.2.2.2.2.1]

private theorem first_step (g : Globals e s L C i j) (h : Image e s L C)
    (hk : C.history.length < 2^b) :
    ∃ t, Exec first s (15*C.history.length+18) t ∧ Globals e t L C i j ∧
      t.reg 79 = enc e b (C.eval i j)⁻¹ ∧ t.mem = s.mem := by
  let u := execute initInverse s
  have r : Registers (q := q) u C L.cap L.u L.v L.a L.add L.mul i j :=
    ⟨g.ubase,g.vbase,g.base,g.pivot,g.enter,g.cols,g.cap,g.active,g.qsize,g.add,g.mul⟩
  have hh : Image e u L C := h.congr rfl
  obtain ⟨t,hstep,hi,hm,hregs⟩ := Append.inverse_exec (hh.site r) h.inverse
    (show u.reg 80 = word b L.inv from g.invPtr) hk h.bound.one
  have hsol : Exec first s (6+(15*C.history.length+12)) t :=
    .seq (block_exec initInverse _) hstep
  refine ⟨t, by convert hsol using 1; omega, g.copy ?_,hi,hm⟩
  intro z hz
  rw [hregs z (Or.inr hz.2.2.2.2.2.2.1), init_fixed z hz]
  exact hz.2.2.2.2.2.2.2


private structure LoopAt (s : State b) (cursor count : Nat) : Prop where
  cursor : s.reg 90 = word b cursor
  count : s.reg 91 = word b count

private theorem inc_loop (h : LoopAt s m (p+1)) (one : s.reg 87 = word b 1)
    (fit : p+1 < 2^b) (h1 : 1 < 2^b) :
    LoopAt (execute increment s) (m+1) p := by
  constructor
  · change Bin.eval .add (s.reg 90) (s.reg 87) = _
    rw [h.cursor,one,add]
  · change Bin.eval .sub (s.reg 91) (s.reg 87) = _
    rw [h.count,one,dec fit h1]

private theorem loop_exec (P : State b → Nat → Prop) (cmd : Cmd) (m cl : Nat)
    (fit : m < 2^b)
    (step : ∀ (s : State b) (pos rem : Nat), pos+rem+1 = m →
      LoopAt s pos (rem+1) → P s pos →
      ∃ t, Exec cmd s cl t ∧ LoopAt t (pos+1) rem ∧ P t (pos+1)) :
    ∀ (s : State b) (pos rem : Nat), pos+rem = m → LoopAt s pos rem → P s pos →
      ∃ t, Exec (.loop 91 cmd) s ((cl+2)*rem+1) t ∧ P t m := by
  intro s pos rem
  induction rem generalizing s pos with
  | zero =>
    intro hx hl hp
    refine ⟨s, ?_, by rwa [show m = pos by omega]⟩
    simpa only [Nat.mul_zero, Nat.zero_add] using (Exec.stop (c := cmd) hl.count)
  | succ rem ih =>
    intro hx hl hp
    obtain ⟨u,he,hu,hp'⟩ := step s pos rem (by omega) hl hp
    obtain ⟨t,hl',hr⟩ := ih u (pos+1) (by omega) hu hp'
    have hz : s.reg 91 ≠ word b 0 := by rw [hl.count]; exact nonzero (by omega) (by omega)
    have hn := Exec.more hz he hl'
    refine ⟨t, ?_, hr⟩
    rw [show (cl+2)*(rem+1)+1 = 1+cl+1+((cl+2)*rem+1) by rw [Nat.mul_succ]; omega]
    exact hn

private structure Hold (s₀ s : State b) (e : F ≃ Fin q) (L : Region)
    (C : Cache F r n) (i : Fin r) (j : Fin n) : Prop where
  g : Globals e s L C i j
  image : Image e s L C
  reciprocal : s.reg 79 = enc e b (C.eval i j)⁻¹
  frame : Fresh s₀ s L r n C.history.length

private def SawU (s : State b) (L : Region) (C : Cache F r n)
    (e : F ≃ Fin q) (i : Fin r) (j : Fin n) (pos : Nat) : Prop :=
  ∀ k : Fin r, k.val < pos →
    s.mem (word b (L.left k C.history.length)) = enc e b ((C.prepare i j).u k)

private def SawV (s : State b) (L : Region) (C : Cache F r n)
    (e : F ≃ Fin q) (i : Fin r) (j : Fin n) (pos : Nat) : Prop :=
  ∀ f : Fin n, f.val < pos →
    s.mem (word b (L.right f C.history.length)) = enc e b ((C.prepare i j).v f)

variable {s₀ : State b}

private theorem row_step {m p : Nat}
    (h : Hold s₀ s e L C i j) (pre : SawU s L C e i j m)
    (hl : LoopAt s m (p+1)) (hm : m+p+1 = r) (hr : r < 2^b)
    (room : C.history.length < L.cap) :
    ∃ t, Exec row s (15*C.history.length+35) t ∧
      LoopAt t (m+1) p ∧ Hold s₀ t e L C i j ∧ SawU t L C e i j (m+1) := by
  let k : Fin r := ⟨m, by omega⟩
  let u := execute (setup false) s
  have seq : Registers (q := q) u C L.cap L.u L.v L.a L.add L.mul k j :=
    ⟨h.g.ubase,h.g.vbase,h.g.base,hl.cursor,h.g.enter,h.g.cols,h.g.cap,h.g.active,h.g.qsize,h.g.add,h.g.mul⟩
  have site := (h.image.congr (t := u) rfl).site seq
  have norm : Append.Normalize e u C L.sub i j :=
    ⟨h.g.pivot,h.reciprocal,h.g.sub,h.g.zero,h.g.one,h.g.active,h.image.sub⟩
  have fit := h.image.bound.capacity
  obtain ⟨v, exec, mem, regs⟩ := Append.row_exec site norm h.g.litone h.g.qsize h.g.mul
    (by omega) h.image.bound.one hr.le h.image.bound.card
  let t := execute increment v
  have he : Exec row s (6+((15*C.history.length+27)+2)) t :=
    .seq (block_exec _ _) (exec.seq (block_exec _ _))
  have frame : Fresh s t L r n C.history.length := by
    change Fresh s v L r n C.history.length
    intro a hu hv
    rw [mem]
    exact write_left k _ C.history.length a hu hv
  have hg : Globals e t L C i j := h.g.copy (by
    intro z hz
    rw [inc_fixed z hz, regs z (Or.inr hz.2.2.2.2.2.2.1) hz.2.2.1 hz.2.2.2.1, setup_fixed false z hz])
  have hl' : LoopAt v m (p+1) := by
    constructor
    · rw [regs 90 (by decide) (by decide) (by decide)]
      exact hl.cursor
    · rw [regs 91 (by decide) (by decide) (by decide)]
      exact hl.count
  refine ⟨t, by convert he using 1; omega,
    inc_loop hl' (by rw [regs 87 (by decide) (by decide) (by decide)]; exact h.g.litone)
      (by omega) h.image.bound.one,
    ⟨hg, h.image.fresh frame room, ?_, h.frame.trans frame⟩, ?_⟩
  · change v.reg 79 = _
    rw [regs 79 (by decide) (by decide) (by decide)]
    exact h.reciprocal
  · intro z hz
    change v.mem _ = _
    change v.mem = (u.write (word b (L.left k C.history.length)) _).mem at mem
    rw [mem]
    by_cases hz' : z = k
    · subst z
      rw [State.write_eq]
    · rw [State.write_ne _ _
        (left_neq h.image.bound room room (Or.inl hz'))]
      exact pre z (by have hne : z.val ≠ m := fun h => hz' (Fin.ext h); omega)

private theorem col_step {m p : Nat}
    (h : Hold s₀ s e L C i j) (pre : SawV s L C e i j m) (prev : SawU s L C e i j r)
    (hl : LoopAt s m (p+1)) (hm : m+p+1 = n) (hn : n < 2^b)
    (room : C.history.length < L.cap) :
    ∃ t, Exec col s (15*C.history.length+22) t ∧
      LoopAt t (m+1) p ∧ Hold s₀ t e L C i j ∧ SawV t L C e i j (m+1) ∧ SawU t L C e i j r := by
  let f : Fin n := ⟨m, by omega⟩
  let u := execute (setup true) s
  have seq : Registers (q := q) u C L.cap L.u L.v L.a L.add L.mul i f :=
    ⟨h.g.ubase,h.g.vbase,h.g.base,h.g.pivot,hl.cursor,h.g.cols,h.g.cap,h.g.active,h.g.qsize,h.g.add,h.g.mul⟩
  have site := (h.image.congr (t := u) rfl).site seq
  have fit := h.image.bound.capacity
  obtain ⟨v, exec, mem, regs⟩ := Append.col_exec (j := j) site h.g.active
    (by omega) h.image.bound.one
  let t := execute increment v
  have he : Exec col s (6+((15*C.history.length+14)+2)) t :=
    .seq (block_exec _ _) (exec.seq (block_exec _ _))
  have frame : Fresh s t L r n C.history.length := by
    change Fresh s v L r n C.history.length
    intro a hu hv
    rw [mem]
    exact write_right f _ C.history.length a hu hv
  have hg : Globals e t L C i j := h.g.copy (by
    intro z hz
    rw [inc_fixed z hz, regs z (Or.inr hz.2.2.2.2.2.2.1) hz.2.2.1, setup_fixed true z hz])
  have hl' : LoopAt v m (p+1) := by
    constructor
    · rw [regs 90 (by decide) (by decide)]
      exact hl.cursor
    · rw [regs 91 (by decide) (by decide)]
      exact hl.count
  refine ⟨t, by convert he using 1; omega,
    inc_loop hl' (by rw [regs 87 (by decide) (by decide)]; exact h.g.litone)
      (by omega) h.image.bound.one,
    ⟨hg, h.image.fresh frame room, ?_, h.frame.trans frame⟩, ?_, ?_⟩
  · change v.reg 79 = _
    rw [regs 79 (by decide) (by decide)]
    exact h.reciprocal
  · intro z hz
    change v.mem _ = _
    change v.mem = (u.write (word b (L.right f C.history.length)) _).mem at mem
    rw [mem]
    by_cases hz' : z = f
    · subst z
      rw [State.write_eq]
    · rw [State.write_ne _ _
        (right_neq h.image.bound room room (Or.inl hz'))]
      exact pre z (by have hne : z.val ≠ m := fun h => hz' (Fin.ext h); omega)
  · intro z hz
    change v.mem _ = _
    change v.mem = (u.write (word b (L.right f C.history.length)) _).mem at mem
    rw [mem, State.write_ne _ _ (cross_neq h.image.bound z f room room)]
    exact prev z hz


private theorem row_pass (h : Hold s₀ s e L C i j) (hr : r < 2^b)
    (room : C.history.length < L.cap) :
    ∃ t, Exec rows s ((15*C.history.length+37)*r+3) t ∧
      Hold s₀ t e L C i j ∧ SawU t L C e i j r := by
  let u := execute (start false) s
  let P := fun s pos => Hold s₀ s e L C i j ∧ SawU s L C e i j pos
  have h₁ : LoopAt u 0 r := ⟨rfl,h.g.rows⟩
  have h₂ : P u 0 := ⟨⟨h.g.copy (start_fixed false),h.image.congr rfl,h.reciprocal,h.frame⟩,
    fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩
  have h₃ : ∀ s pos rem, pos+rem+1 = r → LoopAt s pos (rem+1) → P s pos →
        ∃ t, Exec row s (15*C.history.length+35) t ∧ LoopAt t (pos+1) rem ∧ P t (pos+1) :=
    fun _ _ _ heq hloop hs => row_step hs.1 hs.2 hloop heq hr room
  obtain ⟨t, run, out⟩ := loop_exec P row r (15*C.history.length+35) hr h₃ u 0 r (by omega) h₁ h₂
  refine ⟨t, ?_, out⟩
  rw [show (15*C.history.length+37)*r+3 = 2+((15*C.history.length+35+2)*r+1) by ring]
  exact .seq (block_exec (start false) _) run

private theorem col_pass (h : Hold s₀ s e L C i j) (hu : SawU s L C e i j r)
    (hn : n < 2^b) (room : C.history.length < L.cap) :
    ∃ t, Exec cols s ((15*C.history.length+24)*n+3) t ∧
      Hold s₀ t e L C i j ∧ SawV t L C e i j n ∧ SawU t L C e i j r := by
  let u := execute (start true) s
  let P := fun s pos => Hold s₀ s e L C i j ∧ SawV s L C e i j pos ∧ SawU s L C e i j r
  have h₁ : LoopAt u 0 n := ⟨rfl,h.g.cols⟩
  have h₂ : P u 0 := ⟨⟨h.g.copy (start_fixed true),h.image.congr rfl,h.reciprocal,h.frame⟩,
    fun _ ht => False.elim (Nat.not_lt_zero _ ht), hu⟩
  have h₃ : ∀ s pos rem, pos+rem+1 = n → LoopAt s pos (rem+1) → P s pos →
        ∃ t, Exec col s (15*C.history.length+22) t ∧ LoopAt t (pos+1) rem ∧ P t (pos+1) :=
    fun _ _ _ heq hloop hs => col_step hs.1 hs.2.1 hs.2.2 hloop heq hn room
  obtain ⟨t, run, out⟩ := loop_exec P col n (15*C.history.length+22) hn h₃ u 0 n (by omega) h₁ h₂
  refine ⟨t, ?_, out⟩
  rw [show (15*C.history.length+24)*n+3 = 2+((15*C.history.length+22+2)*n+1) by ring]
  exact .seq (block_exec (start true) _) run

/-- Both complete vector scans, one reciprocal, and the atomic count change. -/
def clocks (r n k : Nat) : Nat := 15*k+18 + ((15*k+37)*r+3 + ((15*k+24)*n+3 + 1))

theorem pivot_exec (g : Globals e s L C i j) (h : Image e s L C)
    (hr : r < 2^b) (hn : n < 2^b) (room : C.history.length < L.cap) :
    ∃ t, Exec pivot s (clocks r n C.history.length) t ∧
      Image e t L (C.push (C.prepare i j)) ∧ Globals e t L (C.push (C.prepare i j)) i j ∧
      Fresh s t L r n C.history.length := by
  have fit := h.bound.capacity
  obtain ⟨u, first, g', hinv, mem⟩ := first_step g h (by omega)
  have h' : Hold s u e L C i j :=
    ⟨g', h.congr mem.symm, hinv, fun a _ _ => congrFun mem a⟩
  obtain ⟨v, er, h₂, hu⟩ := row_pass h' hr room
  obtain ⟨w, ec, h₃, hv, hu⟩ := col_pass h₂ hu hn room
  let t := execute commit w
  have emit : Exec pivot s (clocks r n C.history.length) t :=
    .seq first (.seq er (.seq ec (block_exec _ _)))
  have hout := h₃.image.commit room (C.prepare i j) (fun k => hu k k.isLt) (fun f => hv f f.isLt)
  have hg : Globals e t L (C.push (C.prepare i j)) i j := by
    refine ⟨h₃.g.cap,h₃.g.cols,h₃.g.ubase,h₃.g.vbase,h₃.g.base,h₃.g.pivot,h₃.g.invPtr,h₃.g.sub,
      h₃.g.zero,h₃.g.one,?_,h₃.g.litone,h₃.g.qsize,h₃.g.mul,h₃.g.enter,h₃.g.add,h₃.g.rows⟩
    change Bin.eval .add (w.reg 85) (w.reg 87) = _
    rw [h₃.g.active,h₃.g.litone,add]
    simp [Cache.push]
  exact ⟨t, emit, hout.congr rfl, hg, h₃.frame⟩

/-- Fixed bytecode, no abstract future data, and refinement of a real GX
dictionary exchange in the stored coordinates. Arbitrary fixed fields. -/
theorem pivot_run {A : Mat F r n} {basis : Fin r → Fin n}
    (g : Globals e s L C i j) (h : Image e s L C)
    (hr : r < 2^b) (hn : n < 2^b) (room : C.history.length < L.cap)
    (d : WMI.GX.Dictionary A basis C.eval) (nz : C.eval i j ≠ 0) (span : pivot.span < 2^b) :
    ∃ t, run (compile pivot) (clocks r n C.history.length+1) (word b 0) s = some t ∧
      Image e t L (C.push (C.prepare i j)) ∧ Globals e t L (C.push (C.prepare i j)) i j ∧
      WMI.GX.Dictionary A (Function.update basis i j) (C.push (C.prepare i j)).eval ∧
      Fresh s t L r n C.history.length := by
  obtain ⟨t, exec, hout, hg, frame⟩ := pivot_exec g h hr hn room
  refine ⟨t, exec.run_compile span, hout, hg, ?_, frame⟩
  rw [C.push_eval]
  exact d.exchange nz

end WMI.PivotCache.Sweep
