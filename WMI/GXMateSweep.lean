import WMI.GXMateRAM
import WMI.GXReviseRows

/-!
# The scalar mate kernel realizes its complete outgoing row

Every ordinary label has one mate row: free labels go left-to-right,
matched labels go right-to-left. The other orientation is an exchange
row. The scatter preserves the representation of every other vertex,
whether or not its packet is shared with the destination.
-/
namespace WMI.GX.Net.Mate
open WMI.GX.Bits WMI.GX.Dist WMI.RAM

variable {E K : Type} [Field K] {r Δ b : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r} {labels : List E}
variable {e : E} {m : Bool} {d : V E r → ℕ}
variable [DecidableEq E] [DecidableEq K]

def src (e : E) (m : Bool) : V E r := (m,.inl e)
def dst (e : E) (m : Bool) : V E r := (!m,.inl e)

def distance (c : Scale D₀ D₁) (x y : Labels E r) (e : E) (m : Bool) :=
  Bits.Mate.len (x (.inl e)) (y (.inl e)) (c.w e) m

omit [DecidableEq K] in
theorem nonneg (hp : Prices c s x y Δ) (hm : m = decide (matched s e)) :
    0 ≤ distance c x y e m ∧ (m → distance c x y e m = 0) := by
  by_cases h : matched s e
  · obtain ⟨i,he⟩ := h
    have := hp.matched i e he
    have hz : matched s e := ⟨i,he⟩
    simp [hm,hz,distance,Bits.Mate.len,this]
  · have := hp.lower e
    simp [hm,h,distance,Bits.Mate.len]
    omega

theorem only (hp : Prices c s x y Δ) (hm : m = decide (matched s e)) (labels : List E) :
    rows s x y labels (src e m) =
      [⟨src e m,dst e m,(distance c x y e m).toNat⟩] := by
  have ha : src (r:=r) e m ∉ anchors s := by
    rintro h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    have h₁ : false = m := congrArg Prod.fst he
    have h₂ : matched s e := ⟨j,congrArg Prod.snd he⟩
    simp [hm,h₂] at h₁
  rw [rows,row,ite_eq_right ha,List.nil_append]
  by_cases h : matched s e
  · have hh : m = true := hm.trans (decide_eq_true h)
    rw [(nonneg hp hm).2 hh,hh]
    simp [src,dst,rest,back,h]
  · rw [hm,decide_eq_false h]
    simp [src,dst,rest,forward,h,distance,Bits.Mate.len]

theorem exact (hp : Prices c s x y Δ) (hm : m = decide (matched s e))
    (labels : List E) (d : V E r → ℕ) :
    sweep (rows s x y labels (src e m)) d = Function.update d (dst e m)
      (min (d (dst e m)) (d (src e m)+(distance c x y e m).toNat)) := by
  rw [only hp hm]
  rfl

structure Directory (E : Type) (r b : ℕ) where
  addr : V E r → ℕ
  lane : V E r → Fin b
  fits : ∀ v, addr v + Lane.planes r < 2^b
  apart : ∀ u v, u ≠ v →
    (addr u = addr v ∧ lane u ≠ lane v) ∨
      addr u + Lane.planes r ≤ addr v ∨ addr v + Lane.planes r ≤ addr u

def Image (g : Directory E r b) (st : State b) (d : V E r → ℕ) :=
  ∀ v, Bits.Lane st (g.addr v) (Lane.planes r) (g.lane v) (d v)

variable {st t : State b} {g : Directory E r b} {v : V E r} {a : ℕ}

omit [DecidableEq K] in
theorem updated (img : Image g st d)
    (fr : Frame st t (g.addr v) (Lane.planes r))
    (pts : Index.Points st t (g.addr v) (Lane.planes r) (g.lane v) a)
    (hit : Bits.Lane t (g.addr v) (Lane.planes r) (g.lane v) a) :
    Image g t (Function.update d v a) := by
  intro u
  by_cases he : u=v
  · subst u
    rw [Function.update_self]
    exact hit
  · rw [Function.update_of_ne he]
    have l := img u
    rcases g.apart u v he with ⟨hu,hne⟩|sep
    · rw [hu] at l ⊢
      exact pts.keep hne l
    · refine ⟨l.1,?_⟩
      intro j hj
      have hs := g.fits u
      rw [fr.mem _ (by rw [word_exact (by omega)];omega)]
      exact l.2 j hj

theorem invoke (hp : Prices c s x y Δ) (hm : m = decide (matched s e))
    (labels : List E) (img : Image g st d)
    (port : Bits.Mate.Ports st (g.addr (dst e m)) (Lane.planes r) (g.lane (dst e m))
      (d (src e m)) (x (.inl e)) (y (.inl e)) (c.w e) m)
    (ho : d (dst e m) < 2^b) (hd : d (src e m)+(distance c x y e m).toNat < 2^b) :
    ∃ t, Exec Bits.Mate.program st (25*Lane.planes r+20) t ∧
      Frame st t (g.addr (dst e m)) (Lane.planes r) ∧
      Image g t (sweep (rows s x y labels (src e m)) d) := by
  obtain ⟨t,run,fr,pts,hit⟩ := Bits.Mate.run port (img (dst e m)) (nonneg hp hm).1 ho hd
  rw [exact hp hm]
  exact ⟨t,run,fr,updated img fr pts hit⟩

end WMI.GX.Net.Mate

namespace WMI.GX.Dist.Wave

variable {U : Type} [DecidableEq U] {m : Mark U} {adj : Dial.Adjacency U}
    {es : List (Edge U)} {vs us : List U}

/-- The source value of any activation remains the original threshold,
even after arbitrarily many earlier entries of this same wave. -/
theorem current (rows : ∀ v, Dial.Row es v (adj v)) (part : us ⊆ front vs m)
    {v : U} (hv : Ready m v) :
    sweep (us.flatMap adj) m.label v = m.time := by
  have low : ∀ e ∈ us.flatMap adj, m.time ≤ m.label e.src := by
    intro e he
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp he
    rw [((rows u e).mp ha).2]
    exact (of_decide_eq_true (List.mem_filter.mp (part hu)).2).2.ge
  apply le_antisymm ((sweep_le _ _ _).trans hv.2.le)
  simpa only [hv.2,min_self] using floor low v

end WMI.GX.Dist.Wave
