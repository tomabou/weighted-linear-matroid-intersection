import WMI.CostProfileGroupRoom
import WMI.TensorSchurTile
import WMI.CostProfileSchur

/-! Algebraic and physical glue for the resident group input. These
facts use the actual scalar coefficient slab and selected-row tape,
which are outside all transient packed-product writes. -/
namespace WMI.Cost.ProfileDriver.Groups.ABI

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune WMI.TensorPrune.Order
open WMI.TensorPrune.GatherSetup
open WMI.PivotCache.FieldInit (span)
variable {F : Type} [Field F] {b q H i h off rem cap w m k base sp len lease : ℕ}
variable {s t : State b} {g : Layout}

theorem cut (S : Setup s off rem cap g.packets (lastLanes g) g.lanes)
    (hP : g.packets=Rows.parts g.columns g.lanes)
    (hn : 0<g.columns) (hL : 0<g.lanes) (hO : off+rem=g.packets)
    (hR : 0<rem) (hC : 0<cap) :
    SchurTile.Cut g off (min rem cap) (if rem≤cap then lastLanes g else g.lanes) g.lanes := by
  have _ := S.group
  refine ⟨lt_min hR hC,rfl,by omega,?_,?_⟩
  · split
    · exact (count_nonempty g hP hn hL).2.2.2.2
    · rfl
  · intro j hj l hl
    exact local_activity hP hn hL hO hj hl

theorem schur_law
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (R : Fin k → Fin (height h)) (Q : Fin k → Fin g.columns)
    (J : Matrix (Fin k) (Fin k) F) :
    targetLaw (b:=b) g h off len k M
      (Schur.update (top M) (bottom M) R Q J)
      (fun _ => Schur.factor (bottom M) Q J)
      (SchurTile.rhs (top M) R off len) := by
  intro row p lane _ c
  unfold Schur.update
  rw [Matrix.sub_apply]
  congr 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp [Schur.rowBlock,SchurTile.rhs,c]

theorem prefix_safe {lo : ℕ} (T : Footprint s t g q H i h off len base sp)
    (hO : off+len≤g.packets)
    (hLo : imageAt g q H (2*i+1)+height h*rowWords g q≤lo)
    (a : Word b) (h₁ : lo≤a.val) (h₂ : a.val<base) :
    t.mem a=s.mem a := by
  refine T a (fun j hj => Or.inr ?_) (.inl h₂)
  have rowSz := Nat.mul_le_mul_right (rowWords g q) (Nat.succ_le_of_lt hj)
  have width := Nat.mul_le_mul_right q hO
  rw [Nat.succ_mul] at rowSz
  rw [Nat.add_mul] at width
  unfold Tile.dstBase rowWords at *
  omega

theorem row_tape_safe {sel : Fin k → Fin m}
    (T : Footprint s t g q H i h off len (suffix q w m k) sp)
    (hO : off+len≤g.packets)
    (hLo : imageAt g q H (2*i+1)+height h*rowWords g q≤w)
    (hf : suffix q w m k<2^b) (A : Augment.Tape s (outputAt w m k) sel) :
    Augment.Tape t (outputAt w m k) sel := by
  intro j
  have hj := j.isLt
  have hlo : w≤outputAt w m k := by unfold outputAt indexAt pivotAt scratchAt sourceAt;omega
  have hhi : outputAt w m k+j.val<suffix q w m k := by
    have H := tape_before (q:=q) (w:=w) (m:=m) (k:=k)
    omega
  rw [prefix_safe T hO hLo _ (by rw [word_exact (hhi.trans hf)];omega)
    (by rw [word_exact (hhi.trans hf)];exact hhi)]
  exact A j

omit [Field F] in
theorem factor_safe (e : F ≃ Fin q) (X : Matrix (Fin m) (Fin k) F)
    (T : Footprint s t g q H i h off len (suffix q w m k) sp)
    (hO : off+len≤g.packets)
    (hLo : imageAt g q H (2*i+1)+height h*rowWords g q≤w)
    (hf : suffix q w m k<2^b) (A : Broadcast.Raw e s (SchurCoeffBridge.targetAt q w m k) X) :
    Broadcast.Raw e t (SchurCoeffBridge.targetAt q w m k) X := by
  intro i j
  let A0 := SchurCoeffBridge.targetAt q w m k
  have lo : w≤A0 := by
    unfold A0 SchurCoeffBridge.targetAt AugmentBridge.augmentedAt romAt outputAt indexAt pivotAt
      scratchAt sourceAt
    omega
  have hi : A0+(i.val*k+j.val)<suffix q w m k := by
    have H : i.val*k+j.val<m*k := Address.digit_lt i.isLt j.isLt
    unfold suffix A0
    omega
  change t.mem (word b (A0+(i.val*k+j.val)))=_
  rw [prefix_safe T hO hLo _ (by rw [word_exact (hi.trans hf)];omega)
    (by rw [word_exact (hi.trans hf)];exact hi)]
  exact A i j

theorem room_growth {N C E : ℕ} (hm : m≤N+2) (hk : k≤m) (hcap : cap≤m^C)
    (hLease : lease≤(N+2)^E) :
    groupEnd q w m k cap lease≤w+(N+2)^(C+E+(13+2*span q)+3*q+7) := by
  let K := 13+2*span q
  let t := N+2
  let D := C+E+K+3*q+5
  have ht : 2≤t := by unfold t;omega
  have ht' : 0<t := by omega
  have lea (a c : ℕ) (ha : a≤c) : t^a≤t^c := Nat.pow_le_pow_right (by omega) ha
  have c : cap≤t^C := hcap.trans (Nat.pow_le_pow_left hm _)
  have p : m*k≤t^2 := by rw [pow_two];exact Nat.mul_le_mul hm (hk.trans hm)
  have w1 : m*k≤t^(C+2) := p.trans (lea _ _ (by omega))
  have w2 : k*cap≤t^(C+2) := by
    apply (Nat.mul_le_mul (hk.trans hm) c).trans
    rw [← pow_succ']
    exact lea _ _ (by omega)
  have w3 : cap≤t^(C+2) := c.trans (lea _ _ (by omega))
  have dd : dataWords q m k cap≤t^(C+2+3*q) := by
    unfold dataWords
    have Aa : (m*k+k*cap+cap)*q≤(t^(C+2)+t^(C+2)+t^(C+2))*q :=
      Nat.mul_le_mul_right q (Nat.add_le_add (Nat.add_le_add w1 w2) w3)
    have Q : 3*q≤t^(3*q) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ht _)
    refine Aa.trans ?_
    rw [show (t^(C+2)+t^(C+2)+t^(C+2))*q = t^(C+2)*(3*q) by ring,pow_add t (C+2) (3*q)]
    exact Nat.mul_le_mul_left _ Q
  have X : max lease (dataWords q m k cap)≤t^D :=
    max_le (hLease.trans (lea _ _ (by unfold D;omega))) (dd.trans (lea _ _ (by unfold D;omega)))
  have Xc : cap≤t^D := c.trans (lea _ _ (by unfold D;omega))
  have Kp : K≤t^K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ht _)
  have B : K*t^2≤t^D := by
    apply (Nat.mul_le_mul_right _ Kp).trans
    rw [←pow_add]
    exact lea _ _ (by unfold D;omega)
  have bsum : t^D+t^D+t^D≤t^(D+2) := by
    calc
      _ = t^D*3 := by ring
      _ ≤ t^D*t^2 := Nat.mul_le_mul_left _ (by rw [pow_two];nlinarith)
      _ = _ := (pow_add _ _ _).symm
  have hs : suffix q w m k≤w+K*t^2 := suffix_growth hm hk
  have all : suffix q w m k + cap + max lease (dataWords q m k cap) ≤ w+(t^D+t^D+t^D) :=
    calc
      _ ≤ ((w+t^D)+t^D)+t^D :=
        Nat.add_le_add (Nat.add_le_add (hs.trans (Nat.add_le_add_left B w)) Xc) X
      _ = _ := by ac_rfl
  simpa [groupEnd,groupSpan,D,K,t,Nat.add_assoc] using all.trans (Nat.add_le_add_left bsum w)

end WMI.Cost.ProfileDriver.Groups.ABI

