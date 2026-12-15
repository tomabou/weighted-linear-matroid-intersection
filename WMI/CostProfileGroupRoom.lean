import WMI.CostProfileGroupABI

/-! Geometry for one reuseable native group lease. This allocates the
iota tape and both row-major operands, includes the tail scan's ghost
one-past address, and keeps the signed-scalar coefficient slab intact. -/
namespace WMI.Cost.ProfileDriver.Groups.ABI

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.IndexCopy
open WMI.TensorPrune WMI.TensorPrune.GatherSetup
open WMI.PivotCache.FieldInit (span)
variable {F : Type} [Field F] {b q w m k cap cols src off lease : ℕ}
variable {g : Layout}

def dataWords (q m k cap : ℕ) := (m*k+k*cap+cap)*q
def groupSpan (q m k cap lease : ℕ) := cap+max lease (dataWords q m k cap)
def groupEnd (q w m k cap lease : ℕ) := suffix q w m k+groupSpan q m k cap lease

theorem prefix_start : w≤suffix q w m k := by
  unfold suffix SchurCoeffBridge.targetAt AugmentBridge.augmentedAt romAt outputAt
    indexAt pivotAt scratchAt sourceAt
  omega

theorem tape_before : outputAt w m k+k≤suffix q w m k := by
  unfold suffix SchurCoeffBridge.targetAt AugmentBridge.augmentedAt romAt
  omega

theorem product_end : bankAt q w m k cap+lease≤groupEnd q w m k cap lease := by
  unfold bankAt groupEnd groupSpan
  have := le_max_left lease (dataWords q m k cap)
  omega

theorem data_end : bankAt q w m k cap+dataWords q m k cap≤groupEnd q w m k cap lease := by
  unfold bankAt groupEnd groupSpan
  have := le_max_right lease (dataWords q m k cap)
  omega

theorem tail_end (hcols : cols≤cap) :
    rightAt q w m k cap+(cols-1)*q+k*(cols*q)≤groupEnd q w m k cap lease := by
  have B := Nat.mul_le_mul_right q (show m*k+k*cols+(cols-1)≤m*k+k*cap+cap from
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcols) _)
      ((Nat.sub_le cols 1).trans hcols))
  apply le_trans _ (data_end (q:=q) (w:=w) (m:=m) (k:=k) (cap:=cap) (lease:=lease))
  calc
    _ = bankAt q w m k cap+(m*k+k*cols+(cols-1))*q := by unfold rightAt;ring
    _ ≤ _ := Nat.add_le_add_left B _

theorem half_source {row : ℕ} (hsrc : src+m*rowWords g q≤w)
    (hr : row<m) (hg : off+cols≤g.packets) {j : ℕ} (hj : j<cols) :
    src+off*q+row*rowWords g q+j*q+q≤w := by
  have HM := Nat.mul_le_mul_right (rowWords g q) (Nat.succ_le_of_lt hr)
  have HK := Nat.mul_le_mul_right q (show off+j+1≤g.packets by omega)
  rw [Nat.succ_mul] at HM
  simp only [Nat.add_mul,Nat.one_mul] at HK
  unfold rowWords at *
  omega

structure Geom (b q w m k cap cols lease : ℕ) : Prop where
  qFit : q<2^b
  mFit : m<2^b
  kFit : k<2^b
  colsFit : cols<2^b
  areaFit : m*k<2^b
  rowTape : outputAt w m k+k≤suffix q w m k
  colTape : suffix q w m k+cols≤bankAt q w m k cap
  coeff : SchurCoeffBridge.targetAt q w m k+m*k≤bankAt q w m k cap
  broadcastEnd : bankAt q w m k cap+(m*k)*q≤2^b
  tail : rightAt q w m k cap+(cols-1)*q+k*(cols*q)≤2^b
  bankFit : bankAt q w m k cap+lease<2^b
  bankWord : (word b (bankAt q w m k cap)).val=bankAt q w m k cap

theorem geom (hq : q<2^b) (hm : m<2^b) (hk : k≤m) (hc : cols≤cap)
    (hf : groupEnd q w m k cap lease<2^b) : Geom b q w m k cap cols lease := by
  have bfit := (product_end (q:=q) (w:=w) (m:=m) (k:=k) (cap:=cap) (lease:=lease)).trans_lt hf
  have tail := (tail_end (q:=q) (w:=w) (m:=m) (k:=k) (lease:=lease) hc).trans_lt hf
  have harea : m*k≤bankAt q w m k cap := by unfold bankAt suffix;omega
  have hcap : cap≤bankAt q w m k cap := by unfold bankAt;omega
  have band : bankAt q w m k cap+(m*k)*q≤2^b := by unfold rightAt at tail;omega
  refine ⟨hq,hm,hk.trans_lt hm,hc.trans_lt (hcap.trans_lt (by omega)),
    harea.trans_lt (by omega),tape_before,?_,?_,band,tail.le,bfit,word_exact (by omega)⟩
  · unfold bankAt;omega
  · unfold bankAt suffix;omega

theorem gather_room (R : Geom b q w m k cap cols lease)
    (hSrc : src+m*rowWords g q≤w) (hg : off+cols≤g.packets)
    (sel : Fin k → Fin m) :
    let idOf : ℕ → ℕ := fun j => if hj : j<k then (sel ⟨j,hj⟩).val else 0
    RectRoom b q (src+off*q) (outputAt w m k) (suffix q w m k)
      (rowWords g q) q (rightAt q w m k cap) k cols idOf id ∧
    suffix q w m k+cols≤2^b ∧
    ∀ i<k, ∀ j<cols, src+off*q+idOf i*rowWords g q+j*q+q≤suffix q w m k := by
  intro idOf
  have H : ∀ i<k, ∀ j<cols, src+off*q+idOf i*rowWords g q+j*q+q≤suffix q w m k := by
    intro i hi j hj
    have B := half_source (off:=off) hSrc (sel ⟨i,hi⟩).isLt hg hj
    have BB : src+off*q+idOf i*rowWords g q+j*q+q≤w := by
      simpa only [idOf,dite_eq_left hi] using B
    exact BB.trans prefix_start
  have hR : bankAt q w m k cap ≤ rightAt q w m k cap := Nat.le_add_right _ _
  have hL : suffix q w m k ≤ bankAt q w m k cap := Nat.le_add_right _ _
  refine ⟨⟨R.qFit,R.kFit,R.colsFit,?_,R.rowTape.trans (hL.trans hR),
    R.colTape.trans hR,fun j hj z hz => (H j hj z hz).trans (hL.trans hR)⟩,
    R.colTape.trans (by have := R.bankFit;omega),H⟩
  have T := R.tail
  omega

theorem coef_closed :
    suffix q w m k = w+(4*m*k+5*k+2*m+2*span q+2*k*k) := by
  unfold suffix SchurCoeffBridge.targetAt AugmentBridge.augmentedAt romAt outputAt indexAt
    pivotAt scratchAt sourceAt
  ring

theorem suffix_growth {N : ℕ} (hm : m≤N+2) (hk : k≤m) :
    suffix q w m k ≤ w+(13+2*span q)*(N+2)^2 := by
  have hK : k≤N+2 := hk.trans hm
  have mk := Nat.mul_le_mul hm hK
  have kk := Nat.mul_le_mul hK hK
  have hh : N+2≤(N+2)^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have hOne : 1≤(N+2)^2 := Nat.one_le_pow 2 (N+2) (by omega)
  have mk' : m*k≤(N+2)^2 := by simpa only [pow_two] using mk
  have kk' : k*k≤(N+2)^2 := by simpa only [pow_two] using kk
  have hc₁ := Nat.mul_le_mul_left 4 mk'
  have hc₂ := Nat.mul_le_mul_left 5 (hK.trans hh)
  have hc₃ := Nat.mul_le_mul_left 2 (hm.trans hh)
  have hc₄ := Nat.mul_le_mul_left (2*span q) hOne
  have hc₅ := Nat.mul_le_mul_left 2 kk'
  rw [coef_closed]
  rw [Nat.add_mul]
  nlinarith

theorem bank_growth {N D C : ℕ} (hw : w≤(N+2)^D) (hm : m≤N+2) (hk : k≤m)
    (hCap : cap≤m^C) :
    bankAt q w m k cap≤(N+2)^(D+C+(13+2*span q)+5) := by
  let K := 13+2*span q
  let t := N+2
  let Z := D+C+K+3
  have hs := suffix_growth (q:=q) (w:=w) hm hk
  have ht : 2≤t := by unfold t;omega
  have Kp : K≤t^K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ht _)
  have hc : cap≤t^C := hCap.trans (Nat.pow_le_pow_left hm _)
  have Hw : w≤t^Z := hw.trans (Nat.pow_le_pow_right (by omega) (by unfold Z;omega))
  have HK : K*t^2≤t^Z := by
    apply (Nat.mul_le_mul_right _ Kp).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    unfold Z
    omega
  have HC : cap≤t^Z := hc.trans (Nat.pow_le_pow_right (by omega) (by unfold Z;omega))
  have Hsum : t^Z+t^Z+t^Z≤t^(Z+2) := by
    calc
      _ = t^Z*3 := by ring
      _ ≤ t^Z*t^2 := Nat.mul_le_mul_left _ (by rw [pow_two];nlinarith)
      _ = _ := (pow_add _ _ _).symm
  unfold bankAt
  have B : suffix q w m k≤w+K*t^2 := hs
  exact ((Nat.add_le_add (B.trans (Nat.add_le_add Hw HK)) HC).trans Hsum)

end WMI.Cost.ProfileDriver.Groups.ABI

