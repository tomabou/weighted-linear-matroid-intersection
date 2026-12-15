import WMI.GXDispatch

/-!
# Broadcast and select, without reloading the deck

The programmed selector changes pending bits and streams. None of
the descriptor fields, matrix symbols, static price packets, or
distance lanes overlap this scratch area.
-/
namespace WMI.GX.Net.Physical.Book.Dispatch
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Search.Lanes Desc Lane Lane.Stream

variable {E K : Type} {r b n j v p : ℕ} {g : Book E K r b} {s t z : State b} {a : Bank}

def Before (g : Book E K r b) (s t : State b) :=
  ∀ x : Word b, x.val < g.time → t.mem x = s.mem x

theorem Before.trans (h : Before g s t) (k : Before g t z) : Before g s z :=
  fun _ hx => (k _ hx).trans (h _ hx)

theorem base_low (g : Book E K r b) : g.space.base ≤ g.time := Nat.le_add_right _ _

theorem field_keep (h : Before g s t) (hp : p+10 ≤ g.space.base) : Desc.same s t p := by
  intro j hj
  have hs : g.time < 2^b := g.space.capacity
  have := base_low g
  exact h _ (by rw [word_exact (by omega)];omega)

def Fixed (i : Reg) :=
  17 < i.val ∧ i.val < 63 ∨ 76 < i.val ∧ i.val < 90 ∨ i.val = 99 ∨ 138 < i.val ∧ i.val < 220 ∨ 223 < i.val

def Kept (s t : State b) := ∀ i, Fixed i → t.reg i = s.reg i

theorem Kept.trans (h : Kept s t) (k : Kept t z) : Kept s z :=
  fun _ hi => (k _ hi).trans (h _ hi)

theorem Before.live {closed : Finset (V E r)} (hf : g.Fit) (h : g.Live a s closed)
    (f : Frame s t g.time (planes r)) : g.Live a t closed := by
  apply Select.Same.live _ hf h
  intro x hx
  exact f.mem x (.inr ((g.work_lower a).trans hx.1))

variable [Field K] {codec : WMI.Packed.Codec K} {u : Exchange.Pointers} {x : K} {yes : Prop}

theorem retain (h : Exchange.Static g a s u j codec x yes v) (fr : Before g s t) :
    Exchange.Static g a t u j codec x yes v := by
  have hs : g.time < 2^b := g.space.capacity
  have ht := base_low g
  refine ⟨h.valid,⟨h.price.1,?_⟩,?_,h.low,?_⟩
  · intro m hm
    have hu := (inside_port h.valid.le (p:=moving a)
      (by unfold moving;split <;> decide)).2.trans (g.frame_hi a)
    rw [fr _ (by rw [word_exact (by omega)];omega)]
    exact h.price.2 m hm
  · obtain ⟨k,he,hl,enc⟩ := h.zero
    refine ⟨k,he,hl,?_⟩
    intro u
    unfold WMI.Packed.hit
    rw [fr _ ((hl u).trans_le ht)]
    exact enc u
  · rw [fr _ (by rw [word_exact (h.low.trans (ht.trans_lt hs))];exact h.low.trans_le ht)]
    exact h.active

variable [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r} {w : V E r}
variable {m : Wave.Mark (V E r)}

theorem keepCard (h : Card g q X Y s p a w) (fr : Before g s t) (low : p+10 ≤ g.space.base) :
    Card g q X Y t p a w := by
  have hf := field_keep fr low
  have h₀ := hf 0 (by decide)
  cases h with
  | dead off no => exact .dead (h₀.trans off) no
  | pair onFlag hm f => exact .pair (h₀.symm ▸ onFlag) hm (f.keep hf)
  | left onFlag f ready =>
    exact .left (h₀.symm ▸ onFlag) (f.keep hf) (fun j hj => retain (ready j hj) fr)
  | right onFlag he f ready =>
    exact .right (h₀.symm ▸ onFlag) he (f.keep hf) (fun i => retain (ready i) fr)

theorem keepDeck (deck : Deck g q X Y s) (fr : Before g s t) (rk : Kept s t) :
    Deck g q X Y t := by
  have eq (a : Bank) (j : ℕ) : addr t a j = addr s a j := by
    rw [addr,addr,rk _ (by have := table_bnd a;unfold Fixed;omega)]
  refine ⟨fun a => ?_,fun a j hj => ?_,?_⟩
  · rw [rk _ (by have := stream_bnd a;unfold Fixed;omega),deck.output]
  · rw [eq];exact deck.low a j hj
  · intro a j v hv
    have hj : j < (g.group a).length := by
      by_contra! hn;rw [List.getElem?_eq_none hn] at hv;contradiction
    rw [eq]
    exact keepCard (deck.cards a j v hv) fr (deck.low a j hj)

def pick := Cmd.seq (Place.send 137 88) Select.program

def Outer (g : Book E K r b) (s t : State b) :=
  ∀ x : Word b, x.val < g.space.base ∨ g.limit ≤ x.val → t.mem x = s.mem x

omit [Field K] [DecidableEq E] in
theorem Outer.trans (h : Outer g s t) (k : Outer g t z) : Outer g s z :=
  fun _ hx => (k _ hx).trans (h _ hx)

structure Running (g : Book E K r b) (q : c.At) (X Y : Labels E r)
    (s : State b) (m : Wave.Mark (V E r)) : Prop where
  fits : g.Fit
  header : Select.Header g s
  deck : Deck g q X Y s
  time : (s.reg 88).val = m.time
  dist : Mate.Image g.directory s m.label
  live : ∀ a, g.Live a s m.closed

def scanCost (g : Book E K r b) (hits : ℕ) :=
  (10*planes r+4) + Select.ticks g.labels.length r b hits

theorem choose (h : Running g q X Y s m) (ht : m.time ≤ 5*r+1) :
    ∃ t, Exec pick s (scanCost g (Wave.front (order g.left g.right g.labels) m).length) t ∧
      Kept s t ∧ Outer g s t ∧ Select.Core g t m ∧ Deck g q X Y t ∧ Clock t r m.time ∧
      (∀ a, Select.Issued g a t m) ∧
      (t.reg 138 ≠ word b 0 ↔ Wave.front (order g.left g.right g.labels) m ≠ []) := by
  have ht₀ : g.time+planes r < 2^b := (Nat.le_add_right _ _).trans_lt h.fits
  obtain ⟨u,e,fr,tm⟩ := Place.send_one h.header.time h.header.width h.time
    (by decide) h.header.big ht₀ (Place.time_fits ht)
  have before : Before g s u := fun x hx => fr.mem x (.inl hx)
  have sf : Stable s u := fun j hj => fr.reg _ (by unfold Safe at hj;omega)
  have hu : Select.Core g u m := ⟨h.fits,header h.header sf,distance_frame h.dist before,tm⟩
  obtain ⟨t,et,out⟩ := Select.run hu (fun a => Before.live h.fits (h.live a) fr)
  have reg : Kept s t := fun j hj => (out.outside j (by unfold Fixed at hj;omega)).trans
    (fr.reg j (by unfold Fixed at hj;omega))
  have low := base_low g
  have hi : g.time + planes r ≤ g.limit := Nat.le_add_right _ _
  have bk : Before g s t := before.trans (fun x hx => out.frame x (.inl (by omega)))
  refine ⟨t,.seq e et,reg,?_,out.core,keepDeck h.deck bk reg,
    ⟨?_,out.core.header.width,out.core.header.big⟩,out.posts,out.hit⟩
  · intro x hx
    rw [out.frame x (by omega),fr.mem x (by omega)]
  · rw [reg _ (by unfold Fixed;decide),h.time]

end WMI.GX.Net.Physical.Book.Dispatch
