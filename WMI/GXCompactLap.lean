import WMI.GXCompactInstall
import WMI.PivotResidentLoop
import WMI.CostReducedDelivery

/-! # Native compact lap, including the branch clock and protected spills -/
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
variable {ℓ N : ℕ} {reorder : Cmd} {Γ K A : ℝ}
set_option maxHeartbeats 2600000

def lap (P : Engines e η g h) (probe reorder : Cmd) (y j : ℕ) :=
  Cmd.seq (VBank.period P probe)
    (.branch 170
      (.seq (.seq (Resume.code P.reserve) (resume P)) (.seq reorder (fresh P.reserve y j .miss)))
      (winning P.reserve y j))

/-- The mirror and original objective arrays survive both outcomes. During
the charged Step reorder, slab 3 and 4 are reusable. -/
def Fence (P : Engines e η g h) (n r : ℕ) (s t : State b) :=
  ∀ x : Word b, x.val<keybase r n ∨
    (PlaceFixed.slabBase P n 5≤x.val ∧ x.val≤P.cell n) → t.mem x=s.mem x

theorem Fence.trans (W : Fence P n r s t) (G : Fence P n r t v) : Fence P n r s v :=
  fun x h => (G x h).trans (W x h)

theorem Wall.fence (W : Wall P n r s t) : Fence P n r s t := by
  intro x h
  rcases h with h|h
  · exact W _ (.inl h)
  · apply W _ (.inr (.inr _))
    unfold VBank.top PlaceFixed.slabBase at *
    omega


def Strand (P : Engines e η g h) (n r : ℕ) (s t : State b) :=
  ∀ x : Word b, x.val<keybase r n ∨
    (PlaceFixed.slabBase P n 5≤x.val ∧ x.val<P.cell n-2) → t.mem x=s.mem x

theorem Strand.trans (W : Strand P n r s t) (G : Strand P n r t v) : Strand P n r s v :=
  fun x h => (G x h).trans (W x h)

theorem Fence.strand (W : Fence P n r s t) : Strand P n r s t :=
  fun _ _ => W _ (by omega)

theorem Fence.pins {o : State b} (W : Fence P n r s t)
    (old : Twin.OuterPins.Image o s (P.cell n)) (S : Twin.Space q r n g h)
    (fit : P.cell n < 2^b) : Twin.OuterPins.Image o t (P.cell n) := by
  apply old.move _ fit
  have := PlaceFixed.slab_margin P S
  intro a lo hi
  exact W a (Or.inr ⟨by omega,hi⟩)

theorem Strand.mirror (W : Strand P n r s t) (S : Twin.Space q r n g h)
    (x : Word b) (lo : P.cell n-3-n≤x.val) (hi : x.val<P.cell n-2) : t.mem x=s.mem x :=
  W _ (.inr ⟨(PlaceFixed.slab_entry P S).1.trans lo,hi⟩)

theorem setupPage {mode : Mode} (I : Present P (PlaceFixed.layout P r n H perm) B s H hb)
    (empty : B.Empty) (A : Twin.Aligned π σ σ B u)
    (stamp : Stamp σ ℓ u) (W : Wages u n s) (keys : Edit.Initial u s (keybase r n) f)
    (input : StateIn s r n u.state.deficit 0 u.q.top (P.cell n) mode)
    (freshMask : u.q.mask=u.p.freshMask u.q.labels)
    (lanes : 2^H≤n+2) (fit : P.cell n+5+(n+r+r)<2^b) :
    ∃ v, Exec (fresh P.reserve y j mode) s
        (Register.cost P.reserve y j mode+ResetMask.length r (n+r)) v ∧
      Page P H hb π σ perm ℓ y j f u B v ∧
      (v.reg 141).val=0 ∧
      (∀ a : Word b, a.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤a.val → v.mem a=s.mem a) := by
  have gap := VBank.top_cell P I.room.old
  have bottom := VBank.axes_top I.room lanes
  obtain ⟨v,exec,output,fresh,marks,actual,cursor,frame⟩ :=
    install (j:=j) (y:=y) I empty A input freshMask stamp.aligned.normal stamp.length
      (bottom.trans (by omega)) fit
  have low : keybase r n+8*(n+r+r)≤P.cell n := (tape_low r n).trans
    ((Nat.le_add_right _ _).trans (I.room.slots_low.trans (bottom.trans (by omega))))
  have low' : Seed.limit r n≤P.cell n :=
    (Nat.le_add_right _ _).trans (I.room.slots_low.trans (bottom.trans (by omega)))
  have wall : Wall P n r s v := fun x _ => frame _ (.inl (by omega))
  have zero : (v.reg 141).val=0 := by rw [output.args.low,word_val,Nat.zero_mod]
  have sync : liveCount B false=liveCount B true := (empty false).trans (empty true).symm
  have keys' : Edit.Initial u v (keybase r n) f := by
    apply Emit.Old.keep keys
    · rw [List.length_map,Physical.Book.Link.size,stamp.length];omega
    intro x _ hi
    rw [List.length_map,Physical.Book.Link.size,stamp.length] at hi
    exact frame x (.inl (by omega))
  have page : Page P H hb π σ perm ℓ y j f u B v :=
    ⟨fresh,Twin.Book.clean empty,sync,A,stamp,by rw [zero];exact output,cursor,
      by omega,actual,marks,keys',W.transfer wall stamp rfl (by omega)⟩
  exact ⟨v,exec,page,zero,frame⟩

variable [DecidableEq E] [DecidableEq F]

def sessionFee (D : Delivery (n:=n) P probe s u) (y j : ℕ) :=
  TwinDual.Generic.parserFee D + 2 + (P.reserve+67+53*(answer (u.liveEntry D.lo).tape).length +
    Register.cost P.reserve y j .win) + 2

def TraceCost (D : Delivery (n:=n) P probe s u) (y j : ℕ) (Γ K : ℝ) :=
  D.lo=(s.reg 141).val ∧
    (sessionFee D y j:ℝ)+2 ≤ ScaleLoop.tariff (n+r) Γ K u s

theorem onHit (U : Page P H hb π σ perm ℓ y j f u B s)
    (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n H perm) H)
    (fits : P.Fits n b)
    (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (width : ptr (P.tier (q+25)) n < 2^b) (lanes : 2^H≤n+2)
    (text : (VBank.period P probe).span<2^b)
    (step : u.Commit z cap es) (paid : TraceCost D y j Γ K)
    (count : liveCount B false=k) (reorder : Cmd) :
    let live := answer (u.liveEntry D.lo).tape
    let m := (Stage.Receipt.left (u,cap,es)).length
    ∃ T v a, Exec (lap P probe reorder y j) s a v ∧
      Page P H hb π σ perm ℓ y j (Edit.flag u f live) z T v ∧ Wall P n r s v ∧
      liveCount T false=(k+m)%blockSize r ∧
      (∀ x, quantity x (u.liveEntry (s.reg 141).val).tape +
        z.potential (v.reg 141).val x≤u.potential (s.reg 141).val x) ∧
      ((a+2:ℕ):ℝ) ≤ ScaleLoop.tariff (n+r) Γ K u s +
        (m:ℝ)*Resident.unitFee P r n H + ((k+m)/blockSize r:ℕ)*Resident.fullFee P r n H := by
  intro live m
  obtain ⟨T,t,ops,moves,v,k',go,flag,win,parse,meter,bill,V,frame,_,_,pot,_,_,_,_,_,counts⟩ :=
    hit U D S fits R L width lanes text step
  have ctr := U.synced
  refine ⟨T,v,_,.seq go (.no flag win),V,frame,by rw [counts,count],
    by rw [←paid.1];exact pot,?_⟩
  have pr : ops+1+k'+2 ≤ sessionFee D y j := by unfold sessionFee;omega
  have x := Nat.cast_le (α:=ℝ) |>.mpr pr
  have p := paid.2
  unfold TwinDual.budget at meter
  rw [←ctr,count] at meter
  unfold Resident.fullFee Resident.unitFee m
  push_cast at x meter ⊢
  linarith only [x,p,meter]

end WMI.PivotCache.Rebase.Register.Generic
