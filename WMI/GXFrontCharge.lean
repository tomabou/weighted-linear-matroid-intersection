import WMI.GXFrontImage
import WMI.GXMaskedCharge

/-!
# Charging complete threshold scans against the effective trajectory

The generic meter accepts one fixed per-scan, one per-packet and one
per-activation charge. It is tied to the same chronological tape as
the checked sequence of price adjustments. The exact flat scan clocks
are obtained by choosing `readout`.
-/
namespace WMI.GX.Net.Lane.Stream

structure Rate where
  startup : ℕ
  packet : ℕ
  activation : ℕ

namespace Rate
def total (rate : Rate) (n r b waves count : ℕ) :=
  waves * (rate.packet * packets (2*(n+r)) b + rate.startup) + rate.activation * count
def factor (rate : Rate) :=
  136*rate.packet + 34*rate.startup + 4*rate.activation
def readout (r : ℕ) : Rate := ⟨2,11*planes r+17,0⟩

theorem readout_sum (n r b waves count : ℕ) :
    (readout r).total n r b waves count =
      waves * Bits.Front.cost (planes r) (packets (2*(n+r)) b) := by
  simp [readout,total,Bits.Front.cost]
theorem readout_bound (r : ℕ) :
    (readout r).factor ≤ 2992*(r+2).log2+17340 := by
  have := planes_le r
  simp only [factor,readout]
  omega

variable {E K : Type} [Field K] {r b : ℕ} [DecidableEq E] {labels : List E}

omit [DecidableEq E] in
theorem vertices (hl : ∀ e, e ∈ labels) {vs : List (V E r)} (h : vs.Nodup) :
    vs.length ≤ 2*(labels.length+r) := by
  have sub : vs ⊆ Net.vertices labels r := fun _ _ => vertices_cover hl _
  exact (h.length_le_of_subset sub).trans_eq (vertices_length _ _)

omit [DecidableEq E] in
theorem upper (rate : Rate) (hl : ∀ e, e ∈ labels)
    {ws : List (List (V E r))} (lim : ws.length ≤ 29*r+5) (h : ws.flatten.Nodup)
    (hb : 0 < b) (hr : 0 < r) (hn : r ≤ labels.length) :
    rate.total labels.length r b ws.length ws.flatten.length * b ≤
      rate.factor * (labels.length*r + labels.length*b) := by
  have hp := Nat.mul_le_mul_left rate.packet (fronts_bound hb hr hn lim)
  have hl₀ := vertices hl h
  have hc := Nat.mul_le_mul_left rate.activation (Nat.mul_le_mul_right b
    (show ws.flatten.length ≤ 4*labels.length by omega))
  have hs := Nat.mul_le_mul_left rate.startup (Nat.mul_le_mul_right b
    (show ws.length ≤ 34*labels.length by omega))
  unfold frontVisits at hp
  unfold total factor
  linarith [Nat.zero_le (rate.startup*labels.length*r),Nat.zero_le (rate.activation*labels.length*r)]

end Rate
end WMI.GX.Net.Lane.Stream

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.GX.Net.Lane.Stream

variable {E K F₀ F₁ : Type} [Field K] {r n b : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]

variable (rate : Rate)

def frontCost (b : ℕ) (z : Receipt c F₀ F₁) :=
  let a := z.1
  let es := z.2.2
  let xe := a.p.editedLeft a.state es a.x
  let ye := a.p.editedRight a.state es a.y
  if es.any (fun e => cost e == .win) then 0 else
    let ws := (shortWaves a.state xe ye a.q.labels).1
    rate.total a.q.labels.length r b ws.length ws.flatten.length

def frontSum (b : ℕ) (tape : List (Receipt c F₀ F₁)) := (tape.map (frontCost rate b)).sum

variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {k : ℕ}
variable [DecidableEq F₀] [DecidableEq F₁]

theorem Burst.unbilled (run : Burst a tape out) (b : ℕ) : frontSum rate b tape = 0 := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    rw [frontSum,List.map_cons,List.sum_cons,←frontSum,ih]
    simp [frontCost,step.2.1]

variable [Fintype E]

theorem Blocks.front_clocks (u : Blocks a tape out k)
    (nd : a.q.labels.Nodup) (len : a.q.labels.length = n) (hr : 0 < r) (hn : r ≤ n)
    (hb : 0 < b) :
    frontSum rate b tape * b ≤ u.size * rate.factor * (n*r+n*b) := by
  induction u with
  | last win done =>
    rw [win.unbilled,Nat.zero_mul]
    exact Nat.zero_le _
  | @more a z next out wins tail cap es k win miss rest _ ih =>
    have hz : z.q.labels = a.q.labels := win.endLabels
    have hz' := miss.effects.2.2.trans hz
    have nd' : z.q.labels.Nodup := by rwa [hz]
    have nextnd : next.q.labels.Nodup := by rwa [hz']
    have after := ih nextnd ((congrArg List.length hz').trans len)
    have ha : frontCost rate b (z,cap,es) * b ≤ rate.factor * (n*r+n*b) := by
      have hh := miss.short hr nd'
      have hle : z.q.labels.length = n := (congrArg List.length hz).trans len
      have i := rate.upper z.q.hl hh.1 hh.2.1 hb hr (hle.symm ▸ hn)
      have no : es.any (fun e => cost e == .win) = false := by simpa using miss.2.1
      simp only [frontCost,no,Bool.false_eq_true,ite_false]
      rwa [hle] at i ⊢
    have he : frontSum rate b (wins ++ (z,cap,es)::tail) = frontCost rate b (z,cap,es)+frontSum rate b tail := by
      rw [frontSum,List.map_append,List.sum_append,←frontSum,win.unbilled,Nat.zero_add,List.map_cons,List.sum_cons]
      rfl
    rw [he,Nat.add_mul,Blocks.size,Nat.succ_mul,Nat.add_mul,Nat.add_comm (_ * _ * _)]
    exact Nat.add_le_add ha after

theorem Paid.front_budget {full : out.state.deficit = 0} {q : Statement c n}
    (link : a.Paid tape out full q) (nd : a.q.labels.Nodup) (hb : 0 < b) :
    (frontSum rate b tape:ℝ) ≤ rate.factor * WMI.Cost.ledger q.buffers (1/b) := by
  obtain ⟨_,_,_,D,k,u,len,init,eq,_⟩ := link
  have hm := u.front_clocks rate nd len q.steps.rankPos q.steps.width hb
  have he : q.steps.size = u.size := by rw [eq];rfl
  rw [←he] at hm
  have hh : (frontSum rate b tape:ℝ)*b ≤ (q.steps.size:ℝ)*rate.factor*((n:ℝ)*r+n*b) := by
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
  have hx : (frontSum rate b tape:ℝ) ≤ rate.factor*((q.steps.size:ℝ)*((n:ℝ)+n*r*(1/b))) := by
    apply le_of_mul_le_mul_right _ hp
    exact hh.trans_eq (by field_simp;ring)
  unfold WMI.Cost.ledger
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (mul_le_mul_of_nonneg_right hstep (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end WMI.GX.Net.Priority.Stage

namespace WMI.GX.Solver
open WMI.Contract WMI.Cost.Trace WMI.GX.Net.Priority WMI.GX.Net.Lane.Stream WMI.Search
variable {F : Type} [Field F] [DecidableEq F] {r n d : ℕ} {a : Problem F r n}

/-- The number counts invocations of the frontier operations on the
same typed tape. It is not a bound for a whole scale implementation. -/
inductive FrontCount (rate : Rate) (a : Problem F r n) (d cut b : ℕ) :
    {i : ℕ} → {m : Match a d i} → Chain a d i m → List (List Log) → ℕ → Prop
  | done (m : Match a d 0) : FrontCount rate a d cut b (.done m) [] 0
  | step {i : ℕ} {m : Match a d (i+1)} (out : Phase m)
      (tape : List (Phase m × ℕ × List Event)) (full : out.state.deficit = 0)
      (R : Round m) (paid : (boot (round m) cover cut).Paid tape out full (charges R))
      {tail : List (List Log)} {rest : Chain a d i R.finish} {k : ℕ}
      (hr : FrontCount rate a d cut b rest tail k) :
      FrontCount rate a d cut b (.more R rest) (tape.map (record (m:=m)) :: tail) (Stage.frontSum rate b tape+k)

variable (rate : Rate) {cut b i : ℕ} {m : Match a d i} {tr : Chain a d i m} {logs : List (List Log)}

theorem Billed.front_count (link : Billed a d cut tr logs) (hb : 0 < b) :
    ∃ k, FrontCount rate a d cut b tr logs k ∧ (k:ℝ) ≤ rate.factor*tr.bill 0 b := by
  induction link with
  | done m => exact ⟨0,.done m,by simp [Chain.bill]⟩
  | @step i m out tape full R paid tail rest ih h =>
    obtain ⟨k,hk,lim⟩ := h
    have hnd : (boot (round m) cover cut).q.labels.Nodup := labels_distinct _ _
    have hp := paid.front_budget rate hnd hb
    refine ⟨_,.step out tape full R paid hk,?_⟩
    rw [Nat.cast_add,Chain.bill,Real.rpow_zero,mul_add]
    exact add_le_add hp lim

theorem FrontCount.bound (ha : a.admissible d)
    {tr : Chain a d (lengthBits r n d) (start ha)} {k : ℕ}
    (rows : FrontCount rate a d cut b tr logs k) (hb : 0 < b) :
    (k:ℝ) ≤ rate.factor * (572*((d:ℝ)+3)*WMI.Cost.L r*
      (WMI.Cost.L n*((n:ℝ)*r+WMI.Cost.Aspect.main n r 0 / b))) := by
  have base {i : ℕ} {m : Match a d i} {chain : Chain a d i m} {records k}
      (q : FrontCount rate a d cut b chain records k) : (k:ℝ) ≤ rate.factor*chain.bill 0 b := by
    induction q with
    | done => simp [Chain.bill]
    | @step i m out tape full R paid tail rest k row ih =>
      have hnd : (boot (round m) cover cut).q.labels.Nodup := labels_distinct _ _
      have hp := paid.front_budget rate hnd hb
      rw [Nat.cast_add,Chain.bill,Real.rpow_zero,mul_add]
      exact add_le_add hp ih
  exact (base rows).trans (mul_le_mul_of_nonneg_left
    (tr.full_bill ha 0 (by exact_mod_cast hb)) (by positivity))

end WMI.GX.Solver
