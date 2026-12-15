import WMI.CostReducedEcho
import WMI.CostReducedInner
import WMI.GXEchoOrder

/-! One reusable compact digit. The actual mirrored phase constructor
and miss reorder are no longer local obligations. The remaining two
inputs are numeric capacity/tariff inequalities and the physical
per-trial search preflight for the chosen same-code backend. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Search
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.Cost (L)
noncomputable section

variable {F : Type} [Field F] {q b r n d g h cut y j : ℕ} {a : Problem F r n}
variable {e : F ≃ Fin q} {η ρ rate : ℝ} {B : Twin.Engines e η g h}
variable {setup left right : Cmd} {K σ : ℕ→ℝ}
local instance decEqEchoReady : DecidableEq F := Classical.decEq F

def echoReorder (B : Twin.Engines e η g h) :=
  Cmd.seq (Register.Generic.rearrange B) (Register.Generic.Echo.orient B)
def echoLap (B : Twin.Engines e η g h) (y j : ℕ) (setup left right : Cmd) :=
  Register.Generic.Echo.lap B (Register.Generic.highProbe setup left right) (echoReorder B) y j

noncomputable def echoUnit (B : Twin.Engines e η g h) (r k : ℕ) :=
  Resident.unitFee B r k 0+ReverseMirror.Place.syncFee B r
noncomputable def echoFlush (B : Twin.Engines e η g h) (r k : ℕ) :=
  Resident.fullFee B r k 0+ReverseMirror.rebuildFee q h r (Seed.cols r k) 0
noncomputable def echoReload (B : Twin.Engines e η g h) (r k b y j : ℕ) :=
  Register.Generic.reload B r k b y j
    ((Register.Generic.arrangeCost B r k:ℝ)+Register.Generic.Echo.sortFee B r k)
noncomputable def echoStart (B : Twin.Engines e η g h) (r k y j : ℕ) :=
  (bootCompactTicks B r k y j:ℝ)+
    ((Register.Generic.Echo.sortFee B r k:ℝ)+(cost B.reserve y j .boot+ResetMask.length r (k+r):ℕ))

structure EchoRoom (B : Twin.Engines e η g h) (r k b y : ℕ) : Prop where
  fits : B.Fits k b
  lease : B.cell k+5+(k+r+r)≤ptr y k
  cell : B.cell k+5+(k+r+r)<2^b
  repair : ptr (B.tier (q+25)) k<2^b
  sort : ptr (SortedStep.slot B+3) k<2^b

structure EchoRates (B : Twin.Engines e η g h) (r k b y j : ℕ) (ρ K σ rate : ℝ) : Prop where
  rates : ScaleLoop.Rates r (k+r) (Resident.admin B r k y j) K (echoUnit B r k)
    (echoFlush B r k) (echoReload B r k b y j) ((r:ℝ)^ρ) σ
  nonneg : 0≤K
  flush : 0≤echoFlush B r k
  last : boundaryFee B r k 0 8+(B.reserve+11:ℕ)≤echoReload B r k b y j
  start : echoStart B r k y j≤3*(σ*(r*light r (k+r) ((r:ℝ)^ρ)))
  total : 102*L r*σ≤rate

variable {hb : 1<b}

theorem compiled_echo_inner (ha : a.admissible d) (range : Rebase.Range r n d b)
    (room : ∀ k, r≤k → k≤r^2 → EchoRoom B r k b y)
    (rates : ∀ k, r≤k → k≤r^2 → EchoRates B r k b y j ρ (K k) (σ k) rate)
    (txt : (ScaleLoop.program (echoLap B y j setup left right) (flushCompact B)).span<2^b)
    (lapText : (Register.Generic.Echo.period B (Register.Generic.highProbe setup left right)).span<2^b)
    (coldText : (WMI.PivotCache.TwinDual.Cold.code q g h 8).span<2^b)
    (mirrorText : (ReverseMirror.Place.boot B).span<2^b)
    (search : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {i : ℕ}
      {m : Current a keep d (i+1)} {u s book perm f},
      keep.card≤r^2 → Budget m → u.q.cut=cut → Leaf B m lab hb y j u s book perm f →
      Register.Generic.Echo.Guard B 0 (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) u perm book s →
      Register.Generic.HighWork B (VBank.Z B r keep.card 0 perm) u s setup left right y (K keep.card)) :
    Inner B a d b cut (compactEcho B y j setup left right (Register.Generic.Echo.orient B)) hb ρ rate := by
  apply inner_compiled
  refine ⟨txt,?_⟩
  intro keep lab i m o hk H X
  have rk := X.banks.room.old.rank
  let k := keep.card
  have V := room k rk hk
  have C := rates k rk hk
  have O := echo_hooks (B:=B) (o:=o) (lab:=lab) (hb:=hb) (y:=y) (j:=j) (cut:=cut) (populate:=Register.Generic.Echo.orient B)
    (A:=(Register.Generic.Echo.sortFee B r k:ℝ)) (K:=K k) ha H range V.fits V.lease V.cell
    V.repair V.sort coldText lapText
    (fun u=>Register.Generic.Echo.populate (z:=u) V.sort mirrorText)
    (fun hc W G=>search (lab:=lab) hk H hc W G)
  exact ⟨_,_,_,_,_,_,_,σ k,O,C.rates,C.nonneg,C.flush,V.fits,V.cell,C.last,C.start,C.total⟩

end
end WMI.Cost.WideOuter.Reduced.Lifecycle




