import WMI.GXPreflightMate

/-! # Modes on the actual sorted index, with a precise write lease -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

variable {start stride : ℕ}

open WMI.Search.LeafCursor WMI.Search.Nested.Dispatch
open WMI.Search.Build (Grid Breaks ModeImage)
open WMI.Search.Build.ModeInput
variable [DecidableEq E] [DecidableEq F] {arc hh : ℕ} {G : Search.Build.Grid b} {xs : List Cuts.Key}

variable {pts : List Native.Point}

theorem mode (M : Recorded u B s G lo arc start stride f xs pts)
    (X : Evidence u B f xs) (R : Envelope lo r n b) (Z : Place G lo n r arc)
    (finish : area lo r n≤d) :
    ∃ t k, Exec WMI.Search.Build.ModeInput.run s k t ∧
      k≤WMI.Search.Build.ModeInput.setup.length+1+76*(2*Seed.cols r n)+9*Cuts.total r ∧
      ModeImage G t d u (Cuts.cuts r xs) pts ∧
      (∀ x : Word b, x.val<plaque lo r n ∨ area lo r n≤x.val → t.mem x=s.mem x) := by
  have hr := M.stored.pos
  have width : 1<b := by have := R.span; unfold Radix.baseBits at this;omega
  have keys : keybase r n+1+8*Seed.cols r n≤lo+30*Seed.cols r n := by
    have := tape_low r n
    have ls := R.low
    unfold SlotsInit.stop at ls
    unfold Seed.cols;omega
  have tags (z) : u.p.tag z<G.n := (M.stored.tag z).trans_eq Z.size.symm
  have ceiling := M.stored.ceiling R
  have small : 2*u.q.top+1<2^b := by omega
  have room := M.ready.room M.count (Cuts.length X.selected) Z.size Z.shape keys width hr Z.limit tags small
  obtain ⟨t,k,E,K,I,fr,_⟩ := M.ready.setup_run (d:=d) M.args M.count Z.shape
    (cuts_tape M.board.image M.breaks ceiling) room X.ordered tags small
      (by rw [Z.shape.2,Z.size];unfold area at finish;omega)
      (by rw [Z.shape.1,Z.size];unfold area at finish;omega)
  rw [M.count,Cuts.length X.selected] at K
  refine ⟨t,k,E,K,I,fun x hx => fr x ?_⟩
  intro a ha o ho
  have ht := (room.points a ha).1
  have hw : a.side.toNat≤1 := by cases a.side <;> decide
  rw [Z.size] at ht
  rw [Z.shape.1,Z.shape.2]
  unfold area plaque at hx
  omega

theorem Board.graph_keep (D : Graph u s lo n) (tag : ∀ z, u.p.tag z<Seed.cols r n)
    (R : Place G lo n r arc)
    (M : ∀ x : Word b, x.val<plaque lo r n → t.mem x=s.mem x) : Graph u t lo n := by
  intro side l
  have ht := tag l
  have hw : side.toNat≤1 := by cases side <;> decide
  have lim := R.limit
  rw [M _ (by unfold area at lim;unfold plaque lease;rw [word_exact (by omega)];omega)]
  exact D side l

omit [DecidableEq E] [DecidableEq F] in
theorem registers {k₁ k₂ : ℕ}
    (E₁ : Exec MateTape.native (execute save s) k₁ v)
    (E₂ : Exec WMI.Search.Build.ModeInput.run v k₂ t)
    (reg : ∀ j, MateTape.Protected j → v.reg j=(execute save s).reg j) :
    ∀ i, (high i ∨ i=52 ∨ i=224 ∨ i=225) → (execute restore t).reg i=s.reg i := by
  intro i h
  have cross := Exec.seq E₁ E₂
  unfold high Trials.shield at h
  rcases h with (((rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl)
  all_goals
    first
      | exact WMI.Packed.Rows.saved cross _ (by decide)
      | exact (WMI.Packed.Rows.saved E₂ 220 (by decide)).trans (reg 220 (.inl rfl))
      | exact (WMI.Packed.Rows.saved E₂ 225 (by decide)).trans (reg 225 (.inr (.inl rfl)))

end WMI.PivotCache.Rebase.Register.Preflight
