import WMI.GXReviseRows

/-!
# Packet counts for the actual activation trace

One left packet invocation covers b ordinary labels; one right packet
invocation covers b basic slots. The additive incomplete-packet term
is linear, not n log n. The scalar clocks below are precisely those of
the arithmetic routines. Pointer preparation, mask production, the
other transitions, and frontier enumeration still need separate code.
-/
namespace WMI.GX.Net.Lane
open WMI.GX.Dist

variable {E K : Type} [Field K] {r b : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r} {labels : List E}
variable [DecidableEq E]

def packets (n b : ℕ) := (n+b-1)/b

theorem covers (n b : ℕ) (hb : 0 < b) :
    n ≤ packets n b * b ∧ packets n b * b ≤ n+b := by
  unfold packets
  have h := Nat.mod_add_div (n+b-1) b
  have := Nat.mod_lt (n+b-1) hb
  rw [Nat.mul_comm]
  omega

def leftCalls (s : c.At) (vs : List (V E r)) :=
  vs.filter (fun v => decide (v ∈ anchors s))

def rightCalls (vs : List (V E r)) :=
  vs.filter (fun v => v.1 && v.2.isLeft)

theorem nleft (s : c.At) {vs : List (V E r)} (h : vs.Nodup) : (leftCalls s vs).length ≤ r := by
  have nd : (leftCalls s vs).Nodup := h.filter _
  rw [←List.toFinset_card_of_nodup nd]
  refine (Finset.card_le_card ?_).trans (anchors_size s)
  intro v hv
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2

omit [DecidableEq E] in
theorem nright (hl : ∀ e, e ∈ labels) {vs : List (V E r)} (h : vs.Nodup) :
    (rightCalls vs).length ≤ labels.length := by
  let domain : List (V E r) := labels.map fun e => (true,.inl e)
  have nd : (rightCalls vs).Nodup := h.filter _
  have sub : rightCalls vs ⊆ domain := by
    rintro ⟨i,e|k⟩ hv
    · cases i with
      | false => simp [rightCalls] at hv
      | true => exact List.mem_map.mpr ⟨e,hl _,rfl⟩
    · simp [rightCalls] at hv
  exact (nd.length_le_of_subset sub).trans (by simp [domain])

def calls (s : c.At) (vs : List (V E r)) (n b : ℕ) :=
  (leftCalls s vs).length * packets n b +
    (rightCalls vs).length * packets r b

theorem calls_bound (s : c.At) (hl : ∀ e, e ∈ labels)
    {vs : List (V E r)} (h : vs.Nodup) (hb : 0 < b) (hn : r ≤ labels.length) :
    calls s vs labels.length b * b ≤ 2*(labels.length*r + labels.length*b) := by
  have hl₀ := Nat.mul_le_mul (nleft s h) (covers labels.length b hb).2
  have hl₁ := Nat.mul_le_mul (nright hl h) (covers r b hb).2
  have hs := Nat.mul_le_mul_right b hn
  unfold calls
  linarith

/-- Charge one complete domain scan per wave, including empty waves.
This counts packet *visits*, separate from the revision code. -/
def frontVisits (n r b waves : ℕ) := waves * packets (2*(n+r)) b

theorem fronts_bound {n waves : ℕ} (hb : 0 < b) (hr : 0 < r) (hn : r ≤ n)
    (h : waves ≤ 29*r+5) :
    frontVisits n r b waves * b ≤ 136*(n*r+n*b) := by
  have h₁ : waves ≤ 34*r := by omega
  have h₂ : packets (2*(n+r)) b * b ≤ 4*n+b := (covers _ _ hb).2.trans (by omega)
  have h₃ := Nat.mul_le_mul h₁ h₂
  unfold frontVisits
  linarith [Nat.mul_le_mul_right b hn,Nat.zero_le (n*b)]

variable [DecidableEq K] [Fintype E]

theorem packet_budget {Δ : ℕ} (h : Prices c s x y Δ) (hl : ∀ e, e ∈ labels) (nd : labels.Nodup)
    (hr : 0 < r) (hn : r ≤ labels.length) (hb : 0 < b) :
    let result := shortWaves s x y labels
    let vs := result.1.flatten
    result.2.label = run (edges s x y labels) (initial s) (Fintype.card (V E r)) ∧
    frontVisits labels.length r b result.1.length * b ≤
      136*(labels.length*r+labels.length*b) ∧
    (calls s vs labels.length b * bill (planes r))*b ≤
      2*(labels.length*r+labels.length*b)*(128*(r+2).log2+664) := by
  obtain ⟨he,hw,hv⟩ := short_exact h hl nd
  refine ⟨he,fronts_bound hb hr hn hw,?_⟩
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul (calls_bound s hl hv hb hn) (bill_le r)

end WMI.GX.Net.Lane
