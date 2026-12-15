import WMI.CostReducedProfileMirror
import WMI.CostReducedStart

/-! Install the mirrored label tape without touching any word of the
actual two compact banks, slots, price keys or prepared input. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net.Priority WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h P cut : ℕ} {a : Problem F r n}
variable {s t : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)}
variable {hb : 1<b}

theorem mirror_armed (T : Armed (a:=a) (d:=d) B s (by omega : 1≤b) (Wide.next m) P lab cut)
    (W : B.cell keep.card<2^b) (loc : P=ProfileMirror.addr B keep.card ∨ B.cell keep.card≤P) :
    ∃ t k, Exec (ProfileMirror.ensure B.reserve) s k t ∧
      k≤ProfileMirror.ticks B.reserve keep.card ∧
      Armed (a:=a) (d:=d) B t (by omega : 1≤b) (Wide.next m) (ProfileMirror.addr B keep.card) lab cut ∧
      t.reg 190=s.reg 190 := by
  have R := T.banks.room
  have A := PlaceFixed.slab_entry B R.old
  have h : 2^0≤keep.card+2 := by norm_num
  have mid : stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0≤
      ProfileMirror.addr B keep.card :=
    (VBank.axes_top R h).trans A.2.1
  obtain ⟨t,k,E,cost,Q,cnt,r₂,frame⟩ :=
    ProfileMirror.move T.profile T.banks.cols R.old W loc
  have I := keep_below T.banks (fun z hz=>frame z (.inl (hz.trans_le mid)))
  have lo : Seed.first r keep.card≤SlotsInit.stop r keep.card := by
    unfold SlotsInit.stop Seed.limit Seed.second; omega
  exact ⟨t,k,E,cost,armed_low Q T.input I T.keys T.weight
    (fun z hz=>frame z (.inl ((hz.trans_le lo).trans_le (R.slots_low.trans mid)))),cnt⟩

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

