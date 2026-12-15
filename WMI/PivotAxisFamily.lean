import WMI.PivotAxisSource
import WMI.PivotAxisBridge
import WMI.SearchPriceCanonicalAxis
import WMI.SearchPreflightComplete
import WMI.SearchClinicKitFamily
import WMI.SearchClinicCapacity
import WMI.GXPreflightBranches
import WMI.GXPreflightTier

/-! # One fixed controller for every ordinary higher-rank input

The scales, accepted trial sizes and graph orders are computed at run
time. The tiling commands and layout exponents are fixed before even
the program-width witness is chosen. There is no search callback or
operator-input premise in the family theorem. -/
namespace WMI.PivotCache.Rebase.Register.Axis
open WMI.RAM WMI.Search WMI.Search.Build WMI.Search.Build.TrialRate
open WMI.Search.Build.Rebase.DynamicLayout WMI.Search.Build.Band
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Contract WMI.Cost
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual
open WMI.Cost.Unified (workExp)
noncomputable section
variable {F : Type} [Field F] [DecidableEq F]
  {q d r n b Q H g h y j cw w e₀ exp minBox : ℕ} {e : F ≃ Fin q} {η time : ℝ}
  {P : Engines e η g h} {A : Problem F r n} {mul : Cmd} {extra : ℕ → Cmd → ℕ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem available (ha : A.admissible d) {hb : 2^H≤b}
    (R : Range r n d b) (hL : 2^H≤n+2) (hy : 1≤y)
    (bits : 1<b) (seven : wordBits 7 n≤b)
    (U : Clinic.UniformKit e η y minBox extra mul w e₀ exp cw time)
    (width : wordBits cw (Window b r n)≤b) :
    CanonicalStages P ha hb y j w 640 w (Preflight.assembled P w) mul mul time := by
  have hr := ha.1
  have hn := ha.2.1
  have kit := U.kit hr hn width
  have disp : degree w y=exp := U.bound.symm
  have large : wordBits (degree w y+2) (Window b r n)≤b :=
    (Nat.mul_le_mul_right _ (by rw [disp];exact U.width_queue)).trans width
  have span := Preflight.radix_sufficient hr large
  have lanes := Clinic.price_planes hn seven
  intro i m orig perm u B s active live order _ t ar
  obtain ⟨θ,I,O⟩ := order.body
  obtain ⟨f,keys⟩ := live.ready.initial
  have S := Preflight.full_base live.ready I O
  have M := Preflight.full ha R active live.ready live.data keys
  have src := lifted_source live.ready ar bits hy large
  exact Preflight.concrete_trial S M ar src hL hn hy span live.ready.position.array large lanes disp.le kit

theorem native_family (P : Engines e η g h) (hg : 9≤g) (positive : 0<η) (d : ℕ) :
    NativeFamily P d := by
  let y := P.reserve+3
  let j : ℕ := 8
  have hy : P.reserve+3≤y := le_rfl
  obtain ⟨mul,w,pad,ex,cw,time,U⟩ := Clinic.uniform_kit e positive y 0 (fun _ _ => 0)
  let pre := Preflight.assembled P w
  refine ⟨0,?_⟩
  intro Q _
  let minSpare := ordinarySpare P Q y j pre mul mul + minimumFactor cw 2 + 7
  refine ⟨y,j,minSpare,pre,mul,mul,hy,?_⟩
  intro spare text floor
  let c := WMI.Cold.factor text q d (workExp d Q spare)
  refine ⟨time,totalPreFactor c 640 (ordinaryStartup P w c Q),U.time_pos.le,?_,?_⟩
  · unfold totalPreFactor preflightFactor headerFactor;positivity
  have wide : spare≤c := by
    have z : d+6+spare≤workExp d Q spare := le_max_left _ _
    unfold c WMI.Cold.factor
    omega
  have sw : minimumFactor cw 2≤c := by unfold minSpare at floor;omega
  have seven : 7≤c := by unfold minSpare at floor;omega
  have ready : ordinarySpare P Q y j pre mul mul≤spare := by unfold minSpare at floor;omega
  intro r n A ha _ mode hb
  have settings₀ := settings (setup:=WMI.Search.Build.prepare pre) (left:=probeLeft e mul)
    (right:=probeRight e mul) P ha hg positive.le hy mode ready text
  have width := local_width ha.2.1 sw
  have clocks : wordBits 7 n≤wordBits c n := Nat.mul_le_mul_right (logUnit n) seven
  have S : CanonicalStages P ha hb y j w 640 w pre mul mul time := available (P:=P) (hb:=hb) (j:=j) (y:=y) ha settings₀.bounds settings₀.spatial.lanes
    (by unfold y;omega) settings₀.site.width clocks U width
  intro i m orig perm u B s active live order pos t arch
  exact S.mobile rfl mode le_rfl active live order pos t arch

end
end WMI.PivotCache.Rebase.Register.Axis
