import WMI.GXCompactSafety
import WMI.CostReducedContinue
import WMI.TwinOuterPins

/-! # Live retained-GX state for the compact controller -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.Search.Cut
variable {ℓ : ℕ}
set_option maxHeartbeats 2000000

/-- The old low input, permanent objective and current digit weights
are not overwritten. The three parked outer registers and mirrored
profile are above all live V-transpose writes, below the journal.
The hardware deficit at cell+4 changes on a hit and is excluded. -/
def Wall (P : Engines e η g h) (n r : ℕ) (s w : State b) :=
  ∀ x : Word b, x.val<keybase r n ∨
    (keybase r n+8*(n+r+r)≤x.val ∧ x.val<Seed.limit r n) ∨
    (VBank.top P n≤x.val ∧ x.val≤P.cell n) → w.mem x=s.mem x

theorem Wall.pins {o : State b} (W : Wall P n r s t)
    (old : Twin.OuterPins.Image o s (P.cell n)) (S : Twin.Space q r n g h)
    (fit : P.cell n < 2^b) : Twin.OuterPins.Image o t (P.cell n) := by
  apply old.move _ fit
  have := VBank.top_cell P S
  intro a lo hi
  exact W a (Or.inr (Or.inr ⟨by omega,hi⟩))

theorem Wall.mirror (W : Wall P n r s t) (S : Twin.Space q r n g h)
    (x : Word b) (lo : P.cell n-3-n≤x.val) (hi : x.val<P.cell n-2) : t.mem x=s.mem x :=
  W _ (.inr (.inr ⟨(PlaceFixed.slab_entry P S).2.1.trans lo,by omega⟩))

theorem Wall.trans (W : Wall P n r s t) (W' : Wall P n r t v) : Wall P n r s v :=
  fun x h => (W' x h).trans (W x h)

def Wages (u : Stage c E E) (n : ℕ) (s : State b) :=
  ∀ j, s.mem (word b ((First.layout r n).wt+u.p.tag (.inl j)))=Signed.enc b (c.w j)

theorem Wages.transfer (W : Wages u n s) (G : Wall P n r s t) (U : Stamp σ ℓ u)
    (tags : z.p.tag=u.p.tag) (lo : keybase r n < 2^b) : Wages z n t := by
  intro a
  have A := U.aligned.normal.1 a
  have L := U.length
  have h : (First.layout r n).wt+u.p.tag (.inl a) < keybase r n := by
    unfold keybase First.layout;dsimp;omega
  rw [tags,G _ (.inl (by rw [word_exact (h.trans lo)];exact h))]
  exact W a

variable [DecidableEq E]

structure Page (P : Engines e η g h) (H : ℕ) (hb : 2^H≤b)
    (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)) (σ : E ≃ Fin (n+r))
    (perm : Shift r n) (ℓ y j : ℕ) (f : V E r → Bool)
    (u : Stage c E E) (B : Twin.Book F r n) (s : State b) : Prop where
  live : VBank.Live P B s H hb perm
  slack : B.slack
  synced : liveCount B false=liveCount B true
  aligned : Twin.Aligned π σ σ B u
  stamp : Stamp σ ℓ u
  output : StateOut s r n u.state.deficit (s.reg 141).val u.q.top (P.cell n) (ptr y n) (ptr j n)
  cursor : u.q.Cursor (s.reg 141).val
  within : (s.reg 141).val ≤ r
  actual : (s.reg 143).val=u.state.deficit
  mark : Mark.Generic.Image (σ:=σ) s (maskStart P n) u
  keys : Edit.Initial u s (keybase r n) f
  wages : Wages u n s

omit [DecidableEq E] in
theorem keep_factors (I : VBank.Live P B s H hb perm) (sl : B.slack)
    (L : 2^H≤n+2) (fit : P.cell n≤2^b)
    (A : Present P (VBank.Z P r n H perm) B t H hb)
    (fr : ∀ a : Word b, stop (VBank.Z P r n H perm) q H≤a.val → a.val<P.cell n → t.mem a=s.mem a) :
    VBank.Live P B t H hb perm := by
  let R := I.axes.room
  refine ⟨A,?_⟩
  intro x j i a
  let ds := ReverseV.stride r q H
  have hj : j.val < (B.cache x).history.length := by simpa only [CrossBlock.permute_length] using j.isLt
  have count := sl x
  unfold blockSize at count
  have rN := Nat.sqrt_le_self r
  have k : j.val≤r := by omega
  have kFit : (j.val/(2^H))*q+q≤ds := ReverseV.slot_bound k
  have hb := (e a).isLt
  have h := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have hc : VBank.addr P n x+(Seed.cols r n)*ds≤P.cell n := by
    have q := PlaceFixed.vTranspose_fits (H:=H) R.old
    have k := PlaceFixed.slab_limit P R.old
    change Seed.cols r n*ds≤PlaceFixed.slabWidth _ _ at q
    unfold VBank.addr PlaceFixed.slabBase at k ⊢
    cases x <;> simp [VBank.slot] at * <;> omega
  have lo := VBank.after R L x
  have hf : VBank.addr P n x+i.val*ds+(j.val/(2^H))*q+(e a).val<P.cell n := by omega
  have bound := word_exact (b:=b) (hf.trans_le fit)
  rw [hit,RowMajor.slot_word]
  change _ ↔ _
  rw [fr _ (by rw [bound];omega) (by rw [bound];exact hf)]
  simpa only [hit,RowMajor.slot_word] using I.factor x j i a

end WMI.PivotCache.Rebase.Register.Generic
