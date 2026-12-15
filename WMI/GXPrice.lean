import WMI.GXTransitions
import WMI.RankCompression

/-!
# Paired prices, mate order and the Hungarian update

Both keys use the same orientation as exchange arcs: left prices are x₀,
right prices are -x₁. Distances can use a finite saturation sentinel, as
long as the Bellman inequalities and terminal bound used below hold.
-/

namespace WMI.GX

def PairOK (matched : Bool) (w : ℤ) (l r : Key) : Prop :=
  if matched then l.p - r.p = w ∧ l.t < r.t
  else w - 1 ≤ l.p - r.p ∧ r.t < l.t

def Eligible (matched : Bool) (w : ℤ) (l r : Key) : Prop :=
  matched = true ∨ l.p - r.p = w - 1

variable {l r s f : Key} {w β : ℤ} {m : Bool} {top D dl dr ds df : ℕ}

theorem PairOK.lower (h : PairOK m w l r) : w - 1 ≤ l.p - r.p := by
  cases m <;> simp [PairOK] at h <;> omega

/-- Reset after one signed digit: both ordinary endpoints are now free. -/
theorem PairOK.double (h : PairOK m w l r) (hb : -1 ≤ β ∧ β ≤ 1) :
    PairOK false (2 * w + β) ⟨2*l.p+1, 1, false⟩ ⟨2*r.p-1, 0, false⟩ := by
  have := h.lower
  simp [PairOK]
  omega

theorem PairOK.scan (h : PairOK m w l r) (hi : ¬ Eligible m w l r) :
    m = false ∧ PairOK m w (l.retire l.t) r := by
  cases m <;> simp [PairOK, Eligible, Key.retire] at *
  omega

/-- Popping a failed pair changes both oriented prices by -1. -/
theorem PairOK.dead (h : PairOK m w l r) (top : ℕ) :
    PairOK m w (l.retire (if m then top else top+1)) (r.retire (if m then top+1 else top)) := by
  cases m <;> simp [PairOK, Key.retire] at * <;> omega

/-- A path pair is flipped once. Its old source is now the new target;
only that endpoint is retired, at one rank above its mate. -/
theorem PairOK.complete (h : PairOK m w l r) (hi : Eligible m w l r) :
    PairOK (!m) w (if m then l.retire (r.t + 1) else l)
      (if m then r else r.retire (l.t + 1)) := by
  cases m <;> simp [PairOK, Eligible, Key.retire] at * <;> omega

/-- Adjustment and reset of the edited marker at the next Step. -/
def liftBy (top D d : ℕ) (v : Key) : Key :=
  ⟨v.p - (↑(D-d) : ℤ), priorityKey top (D-d) v.t, false⟩

theorem liftBy_amount {bound dist : ℤ} (hb : 0 ≤ bound) (hd : 0 ≤ dist) :
    bound - min bound dist = ((bound.toNat - dist.toNat : ℕ) : ℤ) := by omega

theorem Ordered.hungarian (h : Ordered s f) (hs : s.t ≤ top) (hf : f.t ≤ top)
    (htri : (df : ℤ) ≤ ds + (s.p - f.p)) (D : ℕ) :
    Ordered (liftBy top D ds s) (liftBy top D df f) := by
  obtain ⟨hp,ho⟩ := h
  simp only [Ordered, liftBy]
  refine ⟨by omega, fun he => ⟨?_, fun _ => trivial⟩⟩
  apply le_of_not_gt
  rw [priorityKey_lt_iff hs hf]
  by_cases ht : s.p = f.p
  · have := (ho ht).1
    omega
  · omega

/-- Every geodesic exchange up to the chosen terminal becomes tight. -/
theorem tight_lift (ht : (df : ℤ) = ds + (s.p - f.p))
    (hs : ds ≤ D) (hf : df ≤ D) (top : ℕ) :
    (liftBy top D ds s).p = (liftBy top D df f).p := by
  simp only [liftBy]
  omega

/-- Matched endpoints have equal distance. A free right endpoint has
only its left mate as predecessor, so it lies no closer than that mate.
The weak inequality permits saturation of both distances. -/
theorem PairOK.hungarian (h : PairOK m w l r) (hl : l.t ≤ top) (hr : r.t ≤ top)
    (htri : if m then dl = dr else dl ≤ dr ∧ (dr : ℤ) ≤ dl + (l.p - r.p - w + 1)) (D : ℕ) :
    PairOK m w (liftBy top D dl l) (liftBy top D dr r) := by
  cases m
  · simp only [PairOK, liftBy, Bool.false_eq_true, ite_false] at h htri ⊢
    rw [priorityKey_lt_iff hr hl]
    omega
  · simp only [PairOK, liftBy, ite_true] at h htri ⊢
    rw [priorityKey_lt_iff hl hr]
    omega

theorem eligible_lift (ht : (dr : ℤ) = dl + (l.p - r.p - w + 1))
    (hl : dl ≤ D) (hr : dr ≤ D) (top : ℕ) :
    Eligible false w (liftBy top D dl l) (liftBy top D dr r) := by
  simp [Eligible, liftBy]
  omega

def Key.compressed (v : Key) (keys : List ℕ) : Key := {v with t := WMI.compress keys v.t}

theorem Ordered.compressed (h : Ordered s f) (keys : List ℕ) :
    Ordered (s.compressed keys) (f.compressed keys) := by
  refine ⟨h.1, fun he => ⟨compress_mono keys (h.2 he).1, (h.2 he).2⟩⟩

theorem PairOK.compressed (h : PairOK m w l r) (keys : List ℕ)
    (hl : l.t ∈ keys) (hr : r.t ∈ keys) :
    PairOK m w (l.compressed keys) (r.compressed keys) := by
  cases m
  · exact ⟨h.1, compress_strict hr h.2⟩
  · exact ⟨h.1, compress_strict hl h.2⟩

end WMI.GX

