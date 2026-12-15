import WMI.GXPulse

/-!
# Repeated wave execution with no external schedule

The loop count and the threshold are machine state; no list of waves
or row order is read from memory. A transition with an empty front
still pays for all four scans. The returned logical labels are the
labels of the same finite search used in the GX restart.
-/
namespace WMI.GX.Net.Physical.Book.Dispatch
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Desc Lane Lane.Stream

variable {E K : Type} [Field K] {r b n Δ : ℕ} {g : Book E K r b} {s t : State b}
variable [DecidableEq E] [DecidableEq K] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r}
variable {m : Wave.Mark (V E r)}

def flow (g : Book E K r b) (q : c.At) (X Y : Labels E r) (n : ℕ) (m : Wave.Mark (V E r)) :=
  Wave.flow (5*r+1) (order g.left g.right g.labels) (rows q X Y g.labels) n m

theorem recur (g : Book E K r b) (q : c.At) (X Y : Labels E r) (n : ℕ)
    (h : m.time < 5*r+1) :
    flow g q X Y (n+1) m =
      let rest := flow g q X Y n (next g q X Y m)
      (Wave.front (order g.left g.right g.labels) m :: rest.1, rest.2) := by
  rw [flow,Wave.flow,ite_eq_left h]
  rfl

theorem finish (g : Book E K r b) (q : c.At) (X Y : Labels E r) (n : ℕ)
    (h : ¬(0 < n ∧ m.time < 5*r+1)) : flow g q X Y n m = ([],m) := by
  cases n with
  | zero => rfl
  | succ n =>
    have he : ¬ m.time < 5*r+1 := fun ht => h ⟨Nat.succ_pos _,ht⟩
    rw [flow,Wave.flow,ite_eq_right he]

theorem iteration (net : Network g q X Y Δ) (h : Running g q X Y s m)
    (lim : Limit s r n m.time) (cap : ∀ w, m.label w ≤ 5*r+1) :
    let answer := flow g q X Y n m
    ∃ k t, Exec programWave s k t ∧ k ≤ (answer.1.map (charge g q)).sum + 1 ∧
      Pinned s t ∧ Outer g s t ∧ Running g q X Y t answer.2 := by
  induction n generalizing s m with
  | zero =>
    have hz : s.reg 58 = word b 0 := by
      by_contra hn
      exact (Nat.lt_irrefl _ (lim.guard.mp hn).1)
    exact ⟨1,s,.stop hz,le_rfl,fun _ _ => rfl,fun _ _ => rfl,h⟩
  | succ n ih =>
    by_cases lt : m.time < 5*r+1
    · have onFlag := lim.guard.mpr ⟨Nat.succ_pos _,lt⟩
      obtain ⟨k,u,e,hk,fr,st,hu,lim'⟩ := pulse net h lim lt cap
      have cap' (v) : (next g q X Y m).label v ≤ 5*r+1 := by
        rw [label _ _ _ _ cap]
        exact (sweep_le _ _ _).trans (cap v)
      obtain ⟨l,t,et,hl,ft,mt,out⟩ := ih hu lim' cap'
      rw [recur _ _ _ _ _ lt]
      dsimp only
      refine ⟨_,t,.more onFlag e et,?_,fr.trans ft,st.trans mt,out⟩
      rw [List.map_cons,List.sum_cons]
      omega
    · have offFlag : ¬(0 < n+1 ∧ m.time < 5*r+1) := fun h => lt h.2
      have hz : s.reg 58 = word b 0 := by
        by_contra hn
        exact offFlag (lim.guard.mp hn)
      rw [finish _ _ _ _ _ offFlag]
      exact ⟨1,s,.stop hz,le_rfl,fun _ _ => rfl,fun _ _ => rfl,h⟩

theorem searched [Fintype E] (net : Network g q X Y Δ)
    (h : Running g q X Y s ⟨0,Net.initial q,∅⟩)
    (lim : Limit s r (5*(5*r+1)+4*r) 0) :
    let ws := (physicalWaves q X Y g.left g.right g.labels).1
    ∃ k t, Exec programWave s k t ∧ k ≤ (ws.map (charge g q)).sum + 1 ∧
      Pinned s t ∧ Outer g s t ∧
      Mate.Image g.directory t (Dist.run (edges q X Y g.labels) (Net.initial q) (Fintype.card (V E r))) := by
  intro ws
  have cap (v : V E r) : Net.initial q v ≤ 5*r+1 := by
    rcases initial_cases q v with h|h <;> omega
  obtain ⟨k,t,e,hk,fr,st,out⟩ := iteration net h lim cap
  refine ⟨k,t,e,hk,fr,st,?_⟩
  rw [←(short_exact net.prices g.cover g.unique).1,←(Physical.same net.prices
    g.left g.right g.cover g.unique).1]
  exact out.dist

end WMI.GX.Net.Physical.Book.Dispatch
