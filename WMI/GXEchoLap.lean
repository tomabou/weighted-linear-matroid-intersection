import WMI.GXEchoHit




/-! # Native compact lap, including the branch clock and protected spills -/
namespace WMI.PivotCache.Rebase.Register.Generic.Echo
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
  Cmd.seq (period P probe)
    (.branch 170
      (.seq (.seq (Resume.code P.reserve) (resume P)) (.seq reorder (fresh P.reserve y j .miss)))
      (winning P.reserve y j))


noncomputable def unitFee (P : Engines e η g h) (r n H : ℕ) :=
  Resident.unitFee P r n H + ReverseMirror.Place.syncFee P r

noncomputable def fullFee (P : Engines e η g h) (r n H : ℕ) :=
  Resident.fullFee P r n H + ReverseMirror.rebuildFee q h r (Seed.cols r n) H

variable [DecidableEq E] [DecidableEq F]

theorem onHit (U : Page P H hb π σ perm ℓ y j f u B s)
    (G : Guard P H hb π u perm B s)
    (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n H perm) H)
    (fits : P.Fits n b)
    (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (width : ptr (P.tier (q+25)) n < 2^b) (lanes : 2^H≤n+2)
    (text : (period P probe).span<2^b)
    (step : u.Commit z cap es) (paid : TraceCost D y j Γ K)
    (count : liveCount B false=k) (reorder : Cmd) :
    let live := answer (u.liveEntry D.lo).tape
    let m := (Stage.Receipt.left (u,cap,es)).length
    ∃ T v a, Exec (lap P probe reorder y j) s a v ∧
      Page P H hb π σ perm ℓ y j (Edit.flag u f live) z T v ∧ Fence P n r s v ∧
      Guard P H hb π z perm T v ∧
      liveCount T false=(k+m)%blockSize r ∧
      (∀ x, quantity x (u.liveEntry (s.reg 141).val).tape +
        z.potential (v.reg 141).val x≤u.potential (s.reg 141).val x) ∧
      ((a+2:ℕ):ℝ) ≤ ScaleLoop.tariff (n+r) Γ K u s +
        (m:ℝ)*unitFee P r n H + ((k+m)/blockSize r:ℕ)*fullFee P r n H := by
  intro live m
  obtain ⟨T,t,ops,moves,v,k',go,flag,win,parse,meter,bill,V,frame,guard,_,_,pot,counts⟩ :=
    hit U G D S fits R L width lanes text step
  have ctr := U.synced
  refine ⟨T,v,_,.seq go (.no flag win),V,frame,guard,by rw [counts,count],
    by rw [←paid.1];exact pot,?_⟩
  have pr : ops+1+k'+2 ≤ sessionFee D y j := by unfold sessionFee;omega
  have x := Nat.cast_le (α:=ℝ) |>.mpr pr
  have p := paid.2
  unfold TwinDual.budget at meter
  rw [←ctr,count] at meter
  unfold fullFee unitFee Resident.fullFee Resident.unitFee m
  push_cast at x meter ⊢
  linarith only [x,p,meter]

end WMI.PivotCache.Rebase.Register.Generic.Echo
