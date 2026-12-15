import WMI.CostReducedFreshMask
import WMI.PivotRegisterFresh
import WMI.PivotTwinVBank

/-! Runtime register and active-mask installation on an arbitrary typed
GX Step. Both cold and repriced compact stages use this interface. -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Search
open WMI.GX WMI.GX.Net.Priority WMI.PivotCache
open WMI.PivotCache.TwinDual
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Rebase.Register WMI.PivotCache.Rebase.Mark
noncomputable section

variable {E F : Type} [Field F] {b q r n g h H y j : ℕ} {s : State b}
variable {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u : Stage c E E}
variable {σ : E ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)}
variable {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {B : Twin.Book F r n}
variable {perm : Bool→Fin (Seed.cols r n) ≃ Fin (Seed.cols r n)} {hb : 2^H≤b}

theorem install {mode : Mode}
    (W : Present P (PlaceFixed.layout P r n H perm) B s H hb)
    (empty : B.Empty) (A : Twin.Aligned π σ σ B u)
    (input : StateIn s r n u.state.deficit 0 u.q.top (P.cell n) mode)
    (mark : u.q.mask=u.p.freshMask u.q.labels)
    (tags : u.NormalTags) (size : u.q.labels.length=n+r)
    (low : stop (PlaceFixed.layout P r n H perm) q H≤P.cell n+4)
    (room : P.cell n+5+(n+r+r)<2^b) :
    ∃ t, Exec (fresh P.reserve y j mode) s (cost P.reserve y j mode+ResetMask.length r (n+r)) t ∧
      StateOut t r n u.state.deficit 0 u.q.top (P.cell n) (Bank.ptr y n) (Bank.ptr j n) ∧
      VBank.Live P B t H hb perm ∧ Mark.Generic.Image (σ:=σ) t (P.cell n+5) u ∧
      (t.reg 143).val=u.state.deficit ∧ u.q.Cursor (t.reg 141).val ∧
      (∀ z : Word b, z.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤z.val → t.mem z=s.mem z) := by
  classical
  obtain ⟨v,E,C,fr⟩ := Register.exec (j:=P.reserve) input y j
  change StateOut v r n u.state.deficit 0 u.q.top (P.cell n) (Bank.ptr y n) (Bank.ptr j n) at C
  change (∀ x : Word b, x≠word b (P.cell n+4) → v.mem x=s.mem x) at fr
  have registerMem (x : Word b) (h : x.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤x.val) :
      v.mem x=s.mem x := by
    apply fr
    intro eq
    rw [eq,word_exact (by omega : P.cell n+4<2^b)] at h
    omega
  have V := keep_below (t:=v) W (fun z h=>registerMem z (.inl (h.trans_le low)))
  have gap : SlotsInit.stop r n ≤ P.cell n+5 := W.room.slots_low.trans (low.trans (by omega))
  obtain ⟨t,E',M,mem,pins⟩ := Mark.Generic.fresh_mask C.args.labels C.args.rows C.args.limit C.mask
    A (V.one false).labels mark tags size gap room
  have post (z : Word b) (l : z.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤z.val) :
      t.mem z=s.mem z := (mem z (by omega)).trans (registerMem z l)
  have state : StateOut t r n u.state.deficit 0 u.q.top (P.cell n) (Bank.ptr y n) (Bank.ptr j n) := by
    refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
    · exact (mem _ (.inl (by rw [word_exact (by omega)];omega))).trans C.image
    · exact (pins 100 (by decide)).trans C.args.labels
    · exact (pins 102 (by decide)).trans C.args.rows
    · exact (pins 140 (by decide)).trans C.args.limit
    · exact (pins 141 (by decide)).trans C.args.low
    · exact (pins 142 (by decide)).trans C.args.dest
    · exact (pins 143 (by decide)).trans C.args.deficit
    · exact (pins 144 (by decide)).trans C.args.top
    · exact (pins 145 (by decide)).trans C.args.keys
    · exact (pins 146 (by decide)).trans C.args.cut
    · exact (pins 178 (by decide)).trans C.lhs
    · exact (pins 179 (by decide)).trans C.rhs
    · exact (pins 163 (by decide)).trans C.queue
    · exact (pins 165 (by decide)).trans C.head
    · exact (pins 167 (by decide)).trans C.mask
  have W' := keep_below (t:=t) W (fun z h=>post z (.inl (h.trans_le low)))
  refine ⟨t,.seq E E',state,VBank.initial W' empty,M,?_,?_,post⟩
  · rw [state.args.deficit,word_exact (by
      change u.state.deficit<2^b
      have lead := W.room.rfit
      have hr := W.room.old.pos
      have d := (u.seed_bounds 0).2
      omega)]
  · rw [state.args.low,word_val,Nat.zero_mod]
    exact u.q.cursor_zero

end
end WMI.PivotCache.Rebase.Register.Generic
