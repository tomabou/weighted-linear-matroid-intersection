import WMI.PivotAxisOuter
import WMI.PivotAxisStart
import WMI.SearchDynamicWork

/-! # The one remaining online-trial contract at the native aspect

The entrance, exit, parked pins, successful physical updates, reset and
failed reprice/physical resort are the same fixed bytecode across digits.
A trial must be constructed on the live, archive-shielded state; its price
must hold on each eligible cap, not merely the eventual successful cap. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

variable {c : ℕ} {ρ σ lanes : ℝ} {ha : A.admissible d}
variable {setup left right : Cmd}

def calls (P : Engines e η g h) (Q : ℕ) (setup left right : Cmd) : Calls :=
  ⟨setup,left,right,reorder P Q⟩

def code (P : Engines e η g h) (Q y j : ℕ) (setup left right : Cmd) :=
  kernelCode (Packet.make P Q) (calls P Q setup left right) P y j

def TrialsReady (P : Engines e η g h) (_ha : A.admissible d) (hb : 2^H≤b)
    (y j : ℕ) (setup left right : Cmd) (K : ℝ) :=
  ∀ {i} {m : Match A d (i+1)} {orig perm} {u : Solver.Phase m} {B s},
    Active m → Live (plain P m b H) orig (VBank.Z P r n H perm) hb y j u B s →
    Aligned P u B s hb perm → 0<u.state.deficit →
    liftCap P (VBank.Z P r n H perm) u s setup left right y K

structure Settings (P : Engines e η g h) (r n d b H Q y j c : ℕ)
    (setup left right : Cmd) (ρ : ℝ) : Prop where
  site : Packet.Site P r n b H Q
  bounds : Range r n d b
  width : P.Fits n b
  spatial : Cap P r n H b y
  text : (program (calls P Q setup left right) P y j).span<2^b
  bootText : (ReverseMirror.Place.boot P).span<2^b
  dyadic : Dyadic r n H ρ
  bits : b≤c*r

theorem services (A₀ : Settings P r n d b H Q y j c setup left right ρ)
    (Y : TrialsReady P ha hb y j setup left right K)
    (active : Active m) (k₀ : 0≤K) :
    Clients (plain P m b H) (calls P Q setup left right) hb y j (5*K) (reorderFee P c Q H r n ρ) := by
  have hρ := A₀.dyadic.nonneg
  refine ⟨ha,active,A₀.bounds,A₀.width,A₀.spatial,A₀.text,by positivity,?_,accessible _ _ _ _,
    A₀.bootText,?_,?_⟩
  · unfold reorderFee SortedStep.updateFee SortedStep.allowance Export.multiplier heavy L
    positivity
  · intro orig perm u B s T W h
    exact lifted_caps ha.1 k₀ (Y active T W h)
  · intro perm u z cap es B orig s miss mark J _ pins
    exact reorder_exec J miss mark ha A₀.bounds active A₀.site.wide A₀.dyadic A₀.bits
      pins A₀.site.height A₀.site.power

structure Paid (P : Engines e η g h) (r n d H Q y j c : ℕ)
    (K ρ σ : ℝ) : Prop where
  k₀ : 0≤K
  rates : Bound P r n H y j (5*K) (reorderFee P c Q H r n ρ) ρ σ
  startup : (Packet.makeCost P r n d H Q:ℝ) ≤ σ*(r*light r n ρ)
  arm : (activateFee P r n H y j .boot:ℝ) ≤ σ*heavy r n ρ
  exportCost : (fee P r n:ℝ) ≤ σ*heavy r n ρ

def adapter (A₀ : Settings P r n d b H Q y j c setup left right ρ)
    (Y : TrialsReady P ha hb y j setup left right K) (M : Paid P r n d H Q y j c K ρ σ) :
    Adapter P ha hb (Packet.make P Q) (calls P Q setup left right) y j
      (5*K) (reorderFee P c Q H r n ρ) ρ σ where
  area := (Seed.space ha.1 A₀.site.limit).1
  size := A₀.site.width
  cell := A₀.site.cell
  rates := M.rates
  bootCost := M.arm
  exportCost := M.exportCost
  site := fun m=>plain P m b H
  services := fun active=>services (ha:=ha) A₀ Y active M.k₀
  enter := by
    intro i m s S head ctr
    have txt := A₀.spatial.text
    have cap : (Cold.Meta.code q g h (PlaceFixed.edge P)).span<2^b := by
      unfold Cold.Enter.code at txt
      simp only [Cmd.span] at txt
      omega
    obtain ⟨t,k,A,low,T⟩ := Packet.make_exec A₀.site S head ctr cap
    exact ⟨_,_,t,k,A,le_trans (by exact_mod_cast low) M.startup,T⟩

noncomputable def driver (A₀ : Settings P r n d b H Q y j c setup left right ((r:ℝ)^η/lanes))
    (Y : TrialsReady P ha hb y j setup left right K)
    (M : Paid P r n d H Q y j c K ((r:ℝ)^η/lanes) σ) :
    Outer.Kernel (fun x=>e x) ha b (code P Q y j setup left right) η lanes ((102*L r)*σ) :=
  (adapter (ha:=ha) A₀ Y M).kernel

end Axis
end WMI.PivotCache.Rebase.Register
