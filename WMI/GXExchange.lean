import WMI.GXPlace

/-!
# A static row from descriptor fields

These hypotheses on the static memory have no threshold, tentative
labels, or relaxation results.  All matrix symbols and eligibility bits
are ordinary persistent data.  Calls on another row can be interleaved
without losing this representation.
-/
namespace WMI.GX.Net.Physical.Book.Exchange
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Packed.Rows Lane Lane.Stream

variable {E K : Type} [Field K] {r b j v n : ℕ} {g : Book E K r b}
variable {s t z : State b} {a : Bank} {codec : WMI.Packed.Codec K}

structure Pointers where
  zero : ℕ
  avail : ℕ
  jump : ℕ
  step : ℕ

variable {p : Pointers} {x : K} {eligible : Prop}

structure Static (g : Book E K r b) (a : Bank) (s : State b)
    (p : Pointers) (j : ℕ) (codec : WMI.Packed.Codec K)
    (x : K) (eligible : Prop) (v : ℕ) : Prop where
  valid : j/b < g.count a
  price : At (g.space.plan a) s g.space.positive j (moving a) v
  zero : ∃ block, WMI.Packed.slot codec block 0 = word b (p.zero+j/b*p.jump) ∧
    (∀ u, (WMI.Packed.slot codec block u).val < g.space.base) ∧
    WMI.Packed.Enc codec s block (lane g.space.positive j) x
  low : p.avail+j/b*p.step < g.space.base
  active : bit (s.mem (word b (p.avail+j/b*p.step))) (lane g.space.positive j) ↔ eligible

theorem Static.keep (h : Static g a s p j codec x eligible v) (st : g.Still s t) :
    Static g a t p j codec x eligible v := by
  refine ⟨h.valid,⟨h.price.1,?_⟩,?_,h.low,?_⟩
  · intro m hm
    have he : j/b ≤ (g.space.plan a).count := by
      have hl := h.valid.le
      rw [count,g.group_size] at hl
      exact hl
    have hs := (g.space.plan a).space _ he (moving a) (by unfold moving;split <;> decide)
    rw [st _ ?_]
    · exact h.price.2 m hm
    rw [word_exact (by omega)]
    exact .inr (.inr ⟨a,j/b,h.valid.le,Nat.le_add_right _ _,Nat.add_lt_add_left hm _⟩)
  · obtain ⟨k,he,hl,enc⟩ := h.zero
    refine ⟨k,he,hl,?_⟩
    intro u
    unfold WMI.Packed.hit
    rw [st _ (.inl (hl u))]
    exact enc u
  · have hs : g.space.base < 2^b := (Nat.le_add_right _ _).trans_lt g.space.capacity
    rw [st _ (.inl (by rw [word_exact (h.low.trans hs)];exact h.low))]
    exact h.active

structure Ports (g : Book E K r b) (a : Bank) (s : State b) (p : Pointers) (v n : ℕ) : Prop
    extends Place.Header g a s v n where
  base : (s.reg 71).val = g.space.lo a
  count : (s.reg 72).val = packets (extent g.labels.length r a) b
  zero : (s.reg 73).val = p.zero
  avail : (s.reg 74).val = p.avail
  jump : (s.reg 75).val = p.jump
  step : (s.reg 76).val = p.step
  first : p.zero + packets (extent g.labels.length r a) b * p.jump < g.space.lo a
  second : p.avail + packets (extent g.labels.length r a) b * p.step < g.space.lo a

def setup : List Op := [.mov 100 71,.mov 106 135,.mov 109 72,.mov 110 73,
  .mov 111 74,.mov 114 75,.mov 115 76]
def start := Cmd.seq Place.pair (block setup)
def program (side : Bool) := Cmd.seq start (maskedCode side)

omit [Field K] in
theorem Ports.inputs (h : Ports g a s p v n) (fr : Preserved s t) :
    Inputs (execute setup t) (g.space.lo a) (packets (extent g.labels.length r a) b)
      (planes r) p.zero p.avail p.jump p.step := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,h.first,h.second⟩
  · exact (congrArg Fin.val (fr 71 (by decide))).trans h.base
  · exact (congrArg Fin.val (fr 135 (by decide))).trans h.width
  · exact (congrArg Fin.val (fr 72 (by decide))).trans h.count
  · exact (congrArg Fin.val (fr 73 (by decide))).trans h.zero
  · exact (congrArg Fin.val (fr 74 (by decide))).trans h.avail
  · exact (congrArg Fin.val (fr 75 (by decide))).trans h.jump
  · exact (congrArg Fin.val (fr 76 (by decide))).trans h.step

variable [DecidableEq E] {d : V E r → ℕ}

omit [Field K] in
theorem launch (h : Ports g a s p v n) (hv : v < 2^planes r) (ht : n ≤ 5*r+1)
    (img : Mate.Image g.directory s d) :
    ∃ t, Exec start s (20*planes r+15) t ∧ Preserved s t ∧ g.Still s t ∧
      Mate.Image g.directory t d ∧
      (∀ j, At (g.space.plan a) t g.space.positive j (fixed a) v) ∧
      (∀ j, At (g.space.plan a) t g.space.positive j 101 n) ∧
      Inputs t (g.space.lo a) (packets (extent g.labels.length r a) b)
        (planes r) p.zero p.avail p.jump p.step := by
  obtain ⟨u,e,fr,st,mid,fs,tm⟩ := Place.run h.toHeader hv ht img
  refine ⟨execute setup u,?_,?_,st,mid,fs,tm,h.inputs fr⟩
  · rw [show 20*planes r+15 = (20*planes r+8)+setup.length by rfl]
    exact .seq e (block_exec _ _)
  · intro j hj
    have ne (l : Reg) (hl : 100 ≤ l.val ∧ l.val ≤ 124) : j ≠ l := by rintro rfl;omega
    exact (saved (block_exec _ _) j (by
      simp [saves,silent,block,setup,ne 100 (by decide),ne 106 (by decide),ne 109 (by decide),
        ne 110 (by decide),ne 111 (by decide),ne 114 (by decide),ne 115 (by decide)])).trans (fr _ hj)

variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {q : c.At} {Δ : ℕ}
variable {X Y : Labels E r} {i : Fin r} {e u : E} [DecidableEq K]

def ticks (r k : ℕ) := 20*planes r+15+Stream.total r k

theorem left (hp : Prices c q X Y Δ) (hz : g.left.basic = q.b₀) (ha : g.left.A = q.A₀)
    (cap : ∀ v, d v ≤ 5*r+1) (img : Mate.Image g.directory s d)
    (h : Ports g lf s p (serial (X ∘ q.b₀) (X (q.b₀ i))) (d (false,q.b₀ i)))
    (ready : ∀ j, ∀ hj : j < g.labels.length,
      let u := g.left.free g.labels[j]
      Static g lf s p j codec (g.left.grid i g.labels[j]) u.isLeft
        (serial (X ∘ q.b₀) (observed X u))) :
    ∃ t, Exec (program false) s (ticks r (packets g.labels.length b)) t ∧
      Preserved s t ∧ g.Still s t ∧
      Mate.Image g.directory t (sweep (rows q X Y g.labels (false,q.b₀ i)) d) := by
  obtain ⟨u,eu,fr,st,mid,fs,tm,input⟩ := launch h (serial_small _ _) (cap _) img
  obtain ⟨t,et,reg,_,out⟩ := left_exec (codec:=codec) (i:=i) hp hz ha cap mid input (by
    intro j hj
    have l := (ready j hj).keep st
    obtain ⟨k,he,_,enc⟩ := l.zero
    exact ⟨fs _,tm _,l.price,⟨k,he,enc⟩,l.active⟩)
  exact ⟨t,.seq eu et,fun j hj => (reg j hj).trans (fr j hj),
    st.trans (Still.masked (a:=lf) input et),out⟩

theorem right (hp : Prices c q X Y Δ) (hz : g.right.basic = q.b₁) (ha : g.right.A = q.A₁)
    (he : g.right.free u = .inl e)
    (cap : ∀ v, d v ≤ 5*r+1) (img : Mate.Image g.directory s d)
    (h : Ports g rb s p (serial (Y ∘ q.b₁) (Y (.inl e))) (d (true,.inl e)))
    (ready : ∀ i : Fin r, Static g rb s p i.val codec (g.right.grid i u) True
      (serial (Y ∘ q.b₁) (Y (q.b₁ i)))) :
    ∃ t, Exec (program true) s (ticks r (packets r b)) t ∧
      Preserved s t ∧ g.Still s t ∧
      Mate.Image g.directory t (sweep (rows q X Y g.labels (true,.inl e)) d) := by
  obtain ⟨z,eu,fr,st,mid,fs,tm,input⟩ := launch h (serial_small _ _) (cap _) img
  obtain ⟨t,et,reg,_,out⟩ := right_exec (codec:=codec) hp hz ha he cap mid input (by
    intro i
    have l := (ready i).keep st
    obtain ⟨k,he,_,enc⟩ := l.zero
    exact ⟨l.price,tm _,fs _,⟨k,he,enc⟩,l.active⟩)
  exact ⟨t,.seq eu et,fun j hj => (reg j hj).trans (fr j hj),
    st.trans (Still.masked (a:=rb) input et),out⟩

end WMI.GX.Net.Physical.Book.Exchange
