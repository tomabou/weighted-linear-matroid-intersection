import WMI.CostReducedKernel
import WMI.CostReducedBankLease

/-! Every actual reduced startup address fits the original word width.
The reordering/search arena cutoff may be increased separately; the
profile mirror lies inside the already allocated caller's compact cell. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.PivotCache WMI.Packed
open WMI.Cost.Wide WMI.Cost.WideFull WMI.PivotCache.TwinDual WMI.PivotCache.Bank

variable {F : Type} [Field F] {q b r n d g h P G qB cw cv : ℕ} {a : Problem F r n}
variable {s : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h}

theorem room_of_wide (I : Located.Image s e a d P G lab) (rank : 2≤r) (keepRank : r≤keep.card)
    (wide : Mode n r qB) (degree : B.reserve≤qB+4) (left : 9≤g) (qpos : 0<q) (qfit : q<2^b)
    (bits : 1<b) (W₁ : wordBits cw keep.card≤b) (W₂ : wordBits cv keep.card≤b)
    (text : (Cold.Enter.code B).span<2^b) :
    RoomOf B a b cw cv keep P ∧ B.cell keep.card≤P := by
  have H : Geometry.originalEnd r n≤P := I.room.original
  have hi := I.room.profile
  have fit := I.room.endFit
  have W : P+1+keep.card≤2^b := by omega
  have K : keep.card<n :=
    (I.small.trans (Nat.pow_le_pow_right (by omega) (show 2≤3*(qB+4) by omega))).trans_lt wide.1
  have hr : 0<r := by omega
  obtain ⟨input,layout,_,output,_,_⟩ := Geometry.boot_marshal rank I.small wide H W
  have old := B.space hr keepRank
  have cell : B.cell keep.card<P := Geometry.reducedPower rank I.small wide H degree
  have room : B.cell keep.card<2^b := by omega
  have hL : 2^0≤b := by omega
  have hG : 2^0≤logUnit (Seed.cols r keep.card) := by unfold logUnit;omega
  have hM : 2^0≤keep.card+2 := by omega
  have dual := PlaceFixed.room B old left hL hG hM qpos qfit room (identityOrder r keep.card)
  have a : stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0≤B.cell keep.card :=
    PlaceFixed.stops_before_cell B old hM (identityOrder r keep.card)
  have hD : 1≤B.reserve := by unfold Twin.Engines.reserve Bank.next;omega
  have b₀ : keep.card+2≤B.cell keep.card := by
    change keep.card+2≤(keep.card+2)^B.reserve
    simpa using Nat.pow_le_pow_right (by omega : 0<keep.card+2) hD
  exact ⟨⟨hr,keepRank,I.small,K,W₁,W₂,dual,dual.slots_low.trans_lt (a.trans_lt room),room,layout.le,
      a.trans cell.le,input,output,b₀.trans_lt room,text⟩,cell.le⟩

theorem wordBits_reduce {cw C k n : ℕ} (hk : k≤n) (hc : cw≤C) :
    wordBits cw k≤wordBits C n := by
  have b : k+2<2^((n+2).log2+1) := (show k+2≤n+2 by omega).trans_lt Nat.lt_log2_self
  have c := (Nat.log2_lt (by omega : k+2≠0)).mpr b
  unfold wordBits
  exact Nat.mul_le_mul hc (by omega)

theorem stage_power {k j : ℕ} (hr : 2≤r) (hk : k≤r^2)
    (wide : Mode n r qB) (hj : j≤qB+4)
    (W : logUnit n≤b) : ptr j k<2^b := by
  have P : ptr j k ≤ Geometry.threshold r qB :=
    (Nat.pow_le_pow_left (show k+2≤Geometry.compactBase r k by unfold Geometry.compactBase;omega) j).trans
    (Geometry.compactPower hr hk hj)
  have nn : n<2^logUnit n := lt_of_le_of_lt (by omega : n≤n+2) (by unfold logUnit;exact Nat.lt_log2_self)
  exact (P.trans_lt wide.1).trans (nn.trans_le (Nat.pow_le_pow_right (by decide) W))

theorem stage_counter {k : ℕ} (hr : 2≤r) (hk : k≤r^2)
    (wide : Mode n r qB) (hj : B.reserve+3≤qB+4)
    (W : logUnit n≤b) (rk : r≤k) : B.cell k+5+(k+r+r)<2^b := by
  have h := stage_power (r:=r) (k:=k) (j:=B.reserve+3) hr hk wide hj W
  let p := B.cell k
  have h₀ : B.reserve≥1 := by unfold Twin.Engines.reserve Bank.next;omega
  have base : k+2≤p := by
    change k+2≤(k+2)^B.reserve
    simpa using Nat.pow_le_pow_right (by omega : 0<k+2) h₀
  have P : ptr (B.reserve+3) k=p*(k+2)^3 := by
    unfold p Twin.Engines.cell ptr
    rw [pow_add]
  have c : 8≤(k+2)^3 := (by decide : 8≤2^3).trans (Nat.pow_le_pow_left (by omega) _)
  have C := Nat.mul_le_mul_left p c
  rw [P] at h
  change p+5+(k+r+r)<2^b
  omega

end WMI.Cost.WideOuter.Reduced.Lifecycle

