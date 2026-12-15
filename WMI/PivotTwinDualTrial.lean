import WMI.PivotTwinDualPeriod
import WMI.SearchTrialSheet

/-! The actual live-sheet producer (including rejected retry traces)
supplies the journal and parser of the numerical dual period. This
adapter contains no alternate event generator or prefilled tape. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut WMI.Search.Trials
open WMI.PivotCache.Twin.Journal
open WMI.PivotCache.Twin (Engines)
variable {F : Type} [Field F] [DecidableEq F]
  {b q r n d i g h lo base keys p : ℕ} {s : State b} {e : F ≃ Fin q}
  {raw : Problem F r n} {M : Cost.Trace.Match raw d (i+1)} {u : Solver.Phase M}
  {P : Engines e η g h} {J : Trials.Job} {setup left right : Cmd}

theorem spent_mono (J : Trials.Job) : Monotone (Trials.spent J) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Trials.spent]
  exact Nat.le_add_right _ _

def trialDelivery (A : Stage.Launch u lo s base keys p J setup left right) (hr : 0<r)
    (cur : u.q.Cursor lo) (room : P.cell n+4≤p) :
    Delivery (n:=n) P (Stage.probe setup left right) s u where
  lo := lo
  first := p
  tape := J.output ((u.liveEntry lo).accepted r u.q.labels.length)
  queue := J.queue
  budget := 22*(r-lo)+29+Trials.spent J (r.log2+2)
  cur := cur
  room := room
  start := by
    obtain ⟨_,_,_,_,_,_,_,_,_,out,_,_⟩ := A.produce hr cur
    exact out
  run := by
    obtain ⟨t,k,j,run,fee,jn,_,_,data,out,stamp,frame⟩ := A.produce hr cur
    have q := spent_mono J (show j+1≤r.log2+2 by omega)
    exact ⟨t,k,run,fee.trans (by omega),data,stamp,frame⟩

end WMI.PivotCache.TwinDual
