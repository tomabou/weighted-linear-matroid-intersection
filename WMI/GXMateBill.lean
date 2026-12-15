import WMI.GXMateBound
import WMI.GXFrontBill

/-!
# Including scalar mate relaxations in the bounded-width wave meter

One mate call is reserved per activated vertex, including those
that actually have an exchange row or an empty row. This deliberately
overcharges; it doesn't depend on a post hoc count of mate arcs.
The aggregate is still a *kernel* bill, not a whole controller clock.
-/
namespace WMI.GX.Net.Lane.Stream.Rate
open WMI.GX.Bits.Front.Emit

def withMate (r b : ℕ) : Rate :=
  {selection r b with activation := unit b+(25*planes r+20)}

theorem add_mates (n r b waves count : ℕ) :
    (withMate r b).total n r b waves count = (selection r b).total n r b waves count +
      (25*planes r+20)*count := by
  simp only [total,withMate,selection]
  ring

def budget (r b : ℕ) := (withMate r b).factor+2*tariff r

theorem budget_bound (r b : ℕ) :
    budget r b ≤ 3704*(r+2).log2 + 36*(b-1).log2 + 22740 := by
  have := planes_le r
  simp only [budget,withMate,selection,factor,unit,tariff]
  omega

end WMI.GX.Net.Lane.Stream.Rate

namespace WMI.GX.Solver
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth
open WMI.GX.Net WMI.GX.Net.Priority WMI.RAM WMI.Search WMI.GX.Dist WMI.GX.Net.Lane.Stream

variable {F : Type} [Field F] [DecidableEq F] {r n d i cut l k b : ℕ}
    {a : Problem F r n}

theorem SafeTape.invoke {m : Match a d (i+1)} {u z : Phase m} {cap : ℕ} {es : List Event}
    {tape : List (Phase m × ℕ × List Event)} (safe : SafeTape b m tape)
    (hr : 0 < r) (mem : (u,cap,es) ∈ tape) (miss : u.Restart z cap es)
    {mark : Wave.Mark (V (Ground n r) r)} (hd : ∀ v, mark.label v ≤ 5*r+1)
    {us : List (V (Ground n r) r)} (pref : us ⊆ Wave.front (vertices u.q.labels r) mark)
    (e : Ground n r) (ready : Wave.Ready mark (Mate.src e (decide (matched u.state e)))) :
    let x := u.p.editedLeft u.state es u.x
    let y := u.p.editedRight u.state es u.y
    let bit := decide (matched u.state e)
    let d' := sweep (us.flatMap (rows u.state x y u.q.labels)) mark.label
    ∀ (g : Mate.Directory (Ground n r) r b) (st : State b),
      Mate.Image g st d' →
      Bits.Mate.Ports st (g.addr (Mate.dst e bit)) (Lane.planes r) (g.lane (Mate.dst e bit))
        mark.time (x (.inl e)) (y (.inl e)) ((Trace.round m).w e) bit →
      ∃ t, Exec Bits.Mate.program st (25*Lane.planes r+20) t ∧
        Bits.Frame st t (g.addr (Mate.dst e bit)) (Lane.planes r) ∧
        Mate.Image g t (sweep (rows u.state x y u.q.labels (Mate.src e bit)) d') := by
  intro x y bit d' g st img port
  have hp : Prices (Trace.round m) u.state x y u.delta := u.q.priced hr (u.exact.mp miss.1)
  have now : d' (Mate.src e bit) = mark.time := Wave.current
    (rows_source (s:=u.state) (x:=x) (y:=y) u.q.hl) pref ready
  rw [←now] at port
  have still (v) : d' v ≤ 5*r+1 := (sweep_le _ _ v).trans (hd v)
  have hroom : 5*r+1+(Mate.distance (Trace.round m) x y e bit).toNat < 2^b :=
    safe _ mem e bit
  exact Mate.invoke hp rfl _ img port
    (lt_of_le_of_lt (still _) (by omega)) (lt_of_le_of_lt (Nat.add_le_add_right (still _) _) hroom)

def billedWave {m : Match a d (i+1)} (b : ℕ) (tape : List (Phase m × ℕ × List Event)) :=
  Stage.frontSum (Rate.withMate r b) b tape + Stage.maskedMeter b tape

inductive WaveCharge (a : Problem F r n) (d cut b : ℕ) :
    {i : ℕ} → {m : Match a d i} → Chain a d i m → List (List Log) → ℕ → Prop
  | done (m : Match a d 0) : WaveCharge a d cut b (.done m) [] 0
  | step {i : ℕ} {m : Match a d (i+1)} (out : Phase m)
      (tape : List (Phase m × ℕ × List Event)) (full : out.state.deficit = 0)
      (R : Round m) (paid : (boot (Trace.round m) cover cut).Paid tape out full (charges R))
      (safe : SafeTape b m tape)
      {tail : List (List Log)} {rest : Chain a d i R.finish} {k : ℕ}
      (hr : WaveCharge a d cut b rest tail k) :
      WaveCharge a d cut b (.more R rest) (tape.map (record (m:=m)) :: tail)
        (billedWave (m:=m) b tape+k)

variable {m : Match a d i} {tr : Chain a d i m} {logs : List (List Log)}

theorem Billed.wave_charge_aux (P : Program) (Q : ℕ) (hk : d+7 ≤ k) (ha : a.admissible d)
    (link : Billed a d cut tr logs) (hm : MatchSmall m (envelope r l))
    (hl : l+i ≤ lengthBits r n d) :
    let B := wordBits (Cold.factor P Q d k) n
    ∃ t, WaveCharge a d cut B tr logs t ∧ (t:ℝ) ≤ Rate.budget r B*tr.bill 0 B := by
  intro B
  have hb : 0 < B := Nat.mul_pos (Cold.factor_pos _ _ _ _) (by omega)
  induction link generalizing l with
  | done m => exact ⟨0,.done m,by simp [Chain.bill]⟩
  | @step i m out tape full R paid tail rest ih h =>
    obtain ⟨hm',safe⟩ := tape_room P Q hk ha paid hm hl
    obtain ⟨t,ht,lim⟩ := h hm' (by omega)
    have hnd : (boot (Trace.round m) cover cut).q.labels.Nodup := labels_distinct _ _
    have h₀ := paid.front_budget (Rate.withMate r B) hnd hb
    have h₁ := paid.masked_budget hnd hb
    refine ⟨_,.step out tape full R paid safe ht,?_⟩
    rw [Nat.cast_add,Chain.bill,Real.rpow_zero,mul_add]
    apply add_le_add _ lim
    rw [billedWave,Nat.cast_add,Rate.budget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul]
    exact add_le_add h₀ h₁

theorem Billed.wave_charge (P : Program) (Q : ℕ) (hk : d+7 ≤ k) (ha : a.admissible d)
    {chain : Chain a d (lengthBits r n d) (start ha)} (link : Billed a d cut chain logs) :
    let B := wordBits (Cold.factor P Q d k) n
    ∃ t, WaveCharge a d cut B chain logs t ∧ (t:ℝ) ≤ Rate.budget r B*chain.bill 0 B :=
  link.wave_charge_aux P Q hk ha (PriceWidth.init ha) (by omega)

end WMI.GX.Solver
