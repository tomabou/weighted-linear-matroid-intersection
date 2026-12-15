import WMI.GXFormSource

/-! # Joint capacity bounds for source, mate and price programs -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)
variable {E K : Type} {r n b q x z : ℕ} {G : Book E K r b}

def rack (G : Book E K r b) (q x : ℕ) : Rack.Layout := ⟨G.labels.length,r,b,q,x⟩

structure Fits (G : Book E K r b) (q x z : ℕ) : Prop where
  wide : planes r ≤ b
  aspect : r ≤ G.labels.length
  register : z < q
  arena : G.space.base = (rack G q x).base
  high : (rack G q x).stop < 2^b

theorem Fits.limit (h : Fits G q x z) : G.limit = (rack G q x).limit :=
  Rack.Layout.Book_limit (rack G q x) G rfl h.arena

theorem Fits.room (h : Fits G q x z) : G.limit+10*(G.labels.length+r)+2 < 2^b := by
  rw [h.limit]
  exact h.high

theorem Fits.fit (h : Fits G q x z) : G.Fit := by have := h.room;unfold Fit;omega

theorem Fits.slots (h : Fits G q x z) :
    x+8*(G.labels.length+r) < G.space.base := by
  let T := rack G q x
  have hv := T.mask_strict false
  unfold Rack.Layout.maskEnd Rack.Layout.mask Rack.Layout.maskBase Rack.Layout.deckBase at hv
  rw [h.arena]
  change T.dictionary < T.base
  omega

theorem Fits.deck (h : Fits G q x z) (a : Bank) :
    let T := rack G q x
    T.dictionary+2*r ≤ T.deck a ∧
      T.deck a + 10*extent G.labels.length r a ≤ T.maskBase ∧
      T.maskBase < G.space.base := by
  intro T
  refine ⟨T.deck_low _,T.deck_high _,?_⟩
  have hv := T.mask_strict false
  unfold Rack.Layout.maskEnd Rack.Layout.mask at hv
  rw [h.arena];change T.maskBase < T.base;omega

theorem Fits.mask (h : Fits G q x z) (i : Bool) :
    let T := rack G q x
    T.maskBase ≤ T.mask i ∧
      T.mask i+Ink.size b (extent G.labels.length r (target i)) (planes r) < G.space.base := by
  intro T
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [h.arena]
  cases i <;> exact T.mask_strict _

theorem Fits.zeros (h : Fits G q x z) (i : Bool) :
    let T := rack G q x
    ∀ j < extent G.labels.length r (roles i),
      T.support i+z+T.stride i*j+
        packets (extent G.labels.length r (target i)) b*q < G.space.base := by
  intro T j hj
  have eq : T.stride i = packets (extent G.labels.length r (target i)) b*q := by cases i <;> rfl
  have eq' : T.supportWords i = extent G.labels.length r (roles i)*T.stride i+q+1 :=
    by cases i <;> rfl
  have hr := T.support_high i
  rw [Rack.Layout.supportEnd,eq'] at hr
  have sm := Nat.mul_le_mul_right (T.stride i) hj
  rw [Nat.succ_mul,Nat.mul_comm j] at sm
  have := h.register
  rw [←eq,h.arena];change _ < T.base
  omega

theorem Fits.count (h : Fits G q x z) (i : Bank) : G.count i < 2^b := by
  have := (G.count_le i).trans (G.group_bound i)
  have := h.room
  omega

theorem Fits.banks (h : Fits G q x z) (i : Bank) :
    G.work i < 2^b ∧ G.output i < 2^b ∧ G.space.dist i < 2^b := by
  have hw := G.work_fit i h.fit
  have ho := G.ends i
  have h₁ := G.distances i
  have h₂ := h.room
  unfold doneAt at hw ho
  unfold Book.limit at h₂
  omega

theorem Fits.base_lt (h : Fits G q x z) : G.space.base < 2^b :=
  by have := h.slots;exact (Nat.le_add_right _ _).trans_lt G.space.capacity

variable [Field K] {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {nd : u.q.labels.Nodup} {S : Space u.q.labels.length r b}

theorem Fits.cap (h : Fits (u.book nd S) q x z) (i : Bool) :
    let T := rack (u.book nd S) q x
    Plate.Cap u S i (T.mask i) (T.support i+z) (T.stride i) q :=
  ⟨h.wide,(h.mask i).2,h.zeros i⟩

end WMI.GX.Net.Physical.Book.Link.Build.Form
