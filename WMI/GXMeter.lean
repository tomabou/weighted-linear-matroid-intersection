import WMI.GXLaunch
import WMI.GXBilled

/-!
# Charging row bytecode against the exact epoch ledger

The counter below bills an entire `rowProgram` execution for each
left activation and for each ordinary right activation, allowing a
masked placeholder even for a matched right label. The proof relates
this count to the live-entry ledger of the same raw tape. It does not
count the remaining frontier, arena preparation or scalar mate code.
-/

namespace WMI.GX.Net.Lane.Stream

variable {E K : Type} [Field K] {r b : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] {labels : List E}

def tariff (r : ℕ) := 256*(r+2).log2+1370

def chargeRows (s : c.At) (vs : List (V E r)) (n b : ℕ) :=
  (leftCalls s vs).length * work r (packets n b) +
    (rightCalls vs).length * work r (packets r b)

theorem row_clocks (s : c.At) (hl : ∀ e, e ∈ labels)
    {vs : List (V E r)} (h : vs.Nodup) (hb : 0 < b) (hn : r ≤ labels.length) :
    chargeRows s vs labels.length b * b ≤ tariff r * (labels.length*r + labels.length*b) := by
  have hu : chargeRows s vs labels.length b * b =
      calls s vs labels.length b * b * (bill (planes r) + 9) +
      12*(((leftCalls s vs).length+(rightCalls vs).length)*b) := by
    unfold chargeRows calls work clocksRow
    ring
  rw [hu]
  have hx := Nat.mul_le_mul (calls_bound s hl h hb hn)
    (Nat.add_le_add_right (bill_le r) 9)
  have hy := Nat.mul_le_mul_right b (Nat.add_le_add ((nleft s h).trans hn) (nright hl h))
  unfold tariff
  linarith [Nat.zero_le (labels.length*r)]

end WMI.GX.Net.Lane.Stream

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.GX.Net.Lane.Stream

variable {E K F₀ F₁ : Type} [Field K] {r n b : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]

def meterOne (b : ℕ) (z : Receipt c F₀ F₁) :=
  let a := z.1
  let es := z.2.2
  let xe := a.p.editedLeft a.state es a.x
  let ye := a.p.editedRight a.state es a.y
  if es.any (fun e => cost e == .win) then 0 else
    chargeRows a.state (shortWaves a.state xe ye a.q.labels).1.flatten a.q.labels.length b

def meter (b : ℕ) (tape : List (Receipt c F₀ F₁)) := (tape.map (meterOne b)).sum

variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {k : ℕ}
variable [DecidableEq F₀] [DecidableEq F₁]

theorem Burst.free (run : Burst a tape out) (b : ℕ) : meter b tape = 0 := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    rw [meter,List.map_cons,List.sum_cons,←meter,ih]
    simp [meterOne,step.2.1]

variable [Fintype E]

theorem Blocks.row_clocks (u : Blocks a tape out k)
    (nd : a.q.labels.Nodup) (len : a.q.labels.length = n) (hr : 0 < r) (hn : r ≤ n)
    (hb : 0 < b) :
    meter b tape * b ≤ u.size * tariff r * (n*r+n*b) := by
  induction u with
  | last win done =>
    rw [win.free,Nat.zero_mul]
    exact Nat.zero_le _
  | @more a z next out wins tail cap es k win miss rest _ ih =>
    have hz : z.q.labels = a.q.labels := win.endLabels
    have hz' := miss.effects.2.2.trans hz
    have nd' : z.q.labels.Nodup := by rwa [hz]
    have nextnd : next.q.labels.Nodup := by rwa [hz']
    have after := ih nextnd ((congrArg List.length hz').trans len)
    have ha : meterOne b (z,cap,es) * b ≤ tariff r * (n*r+n*b) := by
      have hh := (miss.short hr nd').2.1
      have hle : z.q.labels.length = n := (congrArg List.length hz).trans len
      have i := WMI.GX.Net.Lane.Stream.row_clocks z.state z.q.hl hh hb (hle.symm ▸ hn)
      have no : es.any (fun e => cost e == .win) = false := by simpa using miss.2.1
      simp only [meterOne,no,Bool.false_eq_true,ite_false]
      rwa [hle] at i ⊢
    have he : meter b (wins ++ (z,cap,es)::tail) = meterOne b (z,cap,es)+meter b tail := by
      rw [meter,List.map_append,List.sum_append,←meter,win.free,Nat.zero_add,List.map_cons,List.sum_cons]
      rfl
    rw [he,Nat.add_mul,Blocks.size,Nat.succ_mul,Nat.add_mul,Nat.add_comm (_ * _ * _)]
    exact Nat.add_le_add ha after

theorem Paid.row_budget {full : out.state.deficit = 0} {q : Statement c n}
    (link : a.Paid tape out full q) (nd : a.q.labels.Nodup) (hb : 0 < b) :
    (meter b tape:ℝ) ≤ tariff r * WMI.Cost.ledger q.buffers (1/b) := by
  obtain ⟨_,_,_,D,k,u,len,init,eq,_⟩ := link
  have hm := u.row_clocks nd len q.steps.rankPos q.steps.width hb
  have he : q.steps.size = u.size := by rw [eq];rfl
  rw [←he] at hm
  have hh : (meter b tape:ℝ)*b ≤ (q.steps.size:ℝ)*tariff r*((n:ℝ)*r+n*b) := by
    exact_mod_cast hm
  have hstep : (q.steps.size:ℝ) ≤ q.buffers.fullEvents := by
    have : q.steps.size ≤ q.buffers.fullEvents := by
      unfold WMI.Cost.Buffers.fullEvents
      change q.steps.size ≤ 1+2*q.steps.size+_
      omega
    exact_mod_cast this
  have hwork : 0 ≤ WMI.Cost.workEvents q.steps.scale q.paths.paths := by
    unfold WMI.Cost.workEvents WMI.Cost.Scale.mass WMI.Cost.Epochs.mass
    positivity
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hx : (meter b tape:ℝ) ≤ tariff r*((q.steps.size:ℝ)*((n:ℝ)+n*r*(1/b))) := by
    apply le_of_mul_le_mul_right _ hp
    exact hh.trans_eq (by field_simp;ring)
  unfold WMI.Cost.ledger
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (mul_le_mul_of_nonneg_right hstep (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end WMI.GX.Net.Priority.Stage

namespace WMI.GX.Solver
open WMI.Contract WMI.Cost.Trace WMI.GX.Net.Priority WMI.GX.Net.Lane.Stream WMI.Search
variable {F : Type} [Field F] [DecidableEq F] {r n d : ℕ} {a : Problem F r n}

/-- The number counts invocations of the flat row operations on the
same typed tape. It is not a bound for a whole scale implementation. -/
inductive RowCount (a : Problem F r n) (d cut b : ℕ) :
    {i : ℕ} → {m : Match a d i} → Chain a d i m → List (List Log) → ℕ → Prop
  | done (m : Match a d 0) : RowCount a d cut b (.done m) [] 0
  | step {i : ℕ} {m : Match a d (i+1)} (out : Phase m)
      (tape : List (Phase m × ℕ × List Event)) (full : out.state.deficit = 0)
      (R : Round m) (paid : (boot (round m) cover cut).Paid tape out full (charges R))
      {tail : List (List Log)} {rest : Chain a d i R.finish} {k : ℕ}
      (hr : RowCount a d cut b rest tail k) :
      RowCount a d cut b (.more R rest) (tape.map (record (m:=m)) :: tail) (Stage.meter b tape+k)

variable {cut b i : ℕ} {m : Match a d i} {tr : Chain a d i m} {logs : List (List Log)}

theorem Billed.row_count (link : Billed a d cut tr logs) (hb : 0 < b) :
    ∃ k, RowCount a d cut b tr logs k ∧ (k:ℝ) ≤ tariff r*tr.bill 0 b := by
  induction link with
  | done m => exact ⟨0,.done m,by simp [Chain.bill]⟩
  | @step i m out tape full R paid tail rest ih h =>
    obtain ⟨k,hk,lim⟩ := h
    have hnd : (boot (round m) cover cut).q.labels.Nodup := labels_distinct _ _
    have hp := paid.row_budget hnd hb
    refine ⟨_,.step out tape full R paid hk,?_⟩
    rw [Nat.cast_add,Chain.bill,Real.rpow_zero,mul_add]
    exact add_le_add hp lim

theorem RowCount.bound (ha : a.admissible d)
    {tr : Chain a d (lengthBits r n d) (start ha)} {k : ℕ}
    (rows : RowCount a d cut b tr logs k) (hb : 0 < b) :
    (k:ℝ) ≤ tariff r * (572*((d:ℝ)+3)*WMI.Cost.L r*
      (WMI.Cost.L n*((n:ℝ)*r+WMI.Cost.Aspect.main n r 0 / b))) := by
  have base {i : ℕ} {m : Match a d i} {chain : Chain a d i m} {records k}
      (q : RowCount a d cut b chain records k) : (k:ℝ) ≤ tariff r*chain.bill 0 b := by
    induction q with
    | done => simp [Chain.bill]
    | @step i m out tape full R paid tail rest k row ih =>
      have hnd : (boot (round m) cover cut).q.labels.Nodup := labels_distinct _ _
      have hp := paid.row_budget hnd hb
      rw [Nat.cast_add,Chain.bill,Real.rpow_zero,mul_add]
      exact add_le_add hp ih
  exact (base rows).trans (mul_le_mul_of_nonneg_left
    (tr.full_bill ha 0 (by exact_mod_cast hb)) (by positivity))

end WMI.GX.Solver
