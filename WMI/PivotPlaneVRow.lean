import WMI.PivotPlaneDot

/-!
# Write the next V row directly in resident planes
The output row is V[k] and the counted inner loop reads only V[0..k).
The outer loop increments physical packet addresses, not scalar-lane
coordinates. Costs, physical frames and values are proved together.
-/
namespace WMI.PivotCache.PlaneVRow
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneTerm

variable {F : Type} [Field F] {b q base ul vr acc mt addTmp k stride packets : ℕ}
variable {s t : State b} (enc : F ≃ Fin q)

def bump (q : ℕ) : List Op :=
  [.lit 183 q,.alu .add 175 175 183,.alu .add 177 177 183,
    .alu .add 180 180 183,.alu .sub 191 191 188]

def code : Cmd := .loop 191 (.seq (PlaneDot.code enc) (block (bump q)))

def ticks (q k packets : ℕ) := 1+(PlaneDot.ticks q k+7)*packets

structure Ready (s : State b) (base ul vr acc mt addTmp k stride packets : ℕ) : Prop where
  dot : PlaneDot.PacketArgs s base ul vr acc mt addTmp k stride
  packets : s.reg 191 = word b packets

structure Room (b q base ul vr acc mt addTmp k stride packets : ℕ) : Prop where
  qFit : q < 2^b
  kFit : k < 2^b
  pFit : packets < 2^b
  width : packets*q ≤ stride
  cell : q ≤ stride
  exactly : acc = vr+k*stride
  baseFit : base+packets*q ≤ 2^b
  uFit : ul+k*q ≤ 2^b
  destFit : acc+packets*q ≤ 2^b
  mulFit : mt+q ≤ 2^b
  addFit : addTmp+q ≤ 2^b
  bc : base+packets*q≤acc ∨ acc+packets*q≤base
  uc : ul+k*q≤acc ∨ acc+packets*q≤ul
  bm : base+packets*q≤mt ∨ mt+q≤base
  ba : base+packets*q≤addTmp ∨ addTmp+q≤base
  um : ul+k*q≤mt ∨ mt+q≤ul
  ua : ul+k*q≤addTmp ∨ addTmp+q≤ul
  vm : acc+packets*q≤mt ∨ mt+q≤vr
  va : acc+packets*q≤addTmp ∨ addTmp+q≤vr
  ma : PlaneCell.Apart mt addTmp q

theorem saves (z : Reg) (h : 160 ≤ z.val)
    (h₀ : z≠175) (h₁ : z≠177) (h₂ : z≠180) (h₃ : z≠183)
    (h₄ : z≠184) (h₅ : z≠185) (h₆ : z≠187) (h₇ : z≠191) :
    Rows.saves z (code enc) = true := by
  simp [code,bump,block,Rows.saves,Rows.silent,
    PlaneDot.saves enc z h h₃ h₄ h₅ h₆,h₀,h₁,h₂,h₃,h₇]

def Frame (s t : State b) (acc mt addTmp packets q : ℕ) : Prop :=
  ∀ a : Word b, Outside a acc (packets*q) → Outside a mt q → Outside a addTmp q → t.mem a=s.mem a

theorem row_exec (H : Ready s base ul vr acc mt addTmp k stride packets)
    (R : Room b q base ul vr acc mt addTmp k stride packets) :
    ∃ t, Exec (code enc) s (ticks q k packets) t ∧ Frame s t acc mt addTmp packets q ∧
      (t.reg 180 = word b (acc+packets*q)) ∧
      ∀ p < packets, ∀ (lane : Fin b) (x y : ℕ → F) (z : F),
        (∀ j < k, Enc (Image.codec enc) s (word b (ul+j*q)) lane (x j)) →
        (∀ j < k, Enc (Image.codec enc) s (word b (vr+j*stride+p*q)) lane (y j)) →
        Enc (Image.codec enc) s (word b (base+p*q)) lane z →
        Enc (Image.codec enc) t (word b (acc+p*q)) lane (PlaneDot.fold x y z k) := by
  induction packets generalizing s base vr acc with
  | zero =>
    exact ⟨s,by simpa [code,ticks] using (.stop H.packets : Exec (.loop 191 _) s 1 s),
      (fun _ _ _ _ => rfl),by simpa using H.dot.acc,fun p hp => False.elim (Nat.not_lt_zero p hp)⟩
  | succ n ih =>
    have hbf := R.baseFit
    have huf := R.uFit
    have hdf := R.destFit
    have hv := R.exactly
    have hb := R.width
    have hmt := R.mulFit
    have hat := R.addFit
    have hbc := R.bc; have huc := R.uc; have hbm := R.bm; have hba := R.ba
    have hum := R.um; have hua := R.ua; have hvm := R.vm; have hva := R.va
    have hnf := R.pFit
    simp only [Nat.succ_mul] at hbf hdf hb hbc huc hbm hba hvm hva
    have Hroom : PlaneDot.Fits b q ul vr acc mt addTmp k stride :=
      ⟨R.qFit,R.kFit,huf,by omega,by omega,hmt,hat,R.cell,huc.elim Or.inl (fun h => Or.inr (by omega)),
        Or.inl (by omega),hum,by omega,hua,by omega,by unfold PlaneCell.Apart; omega,
        by unfold PlaneCell.Apart; omega,R.ma⟩
    obtain ⟨a,ha,hF,hA⟩ := PlaneDot.packet_exec enc H.dot Hroom (by omega) (by unfold PlaneCell.Apart; omega)
    let u := execute (bump q) a
    have hp (z : Reg) (hz : 160≤z.val) (h₀ : z≠183) (h₁ : z≠184) (h₂ : z≠185) (h₃ : z≠187) :
        a.reg z=s.reg z := Rows.saved ha z (PlaneDot.saves enc z hz h₀ h₁ h₂ h₃)
    have hr : Ready u (base+q) ul (vr+q) (acc+q) mt addTmp k stride n := ⟨⟨by
      change Bin.eval .add (a.reg 175) (word b q) = _
      rw [(hp 175 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.base,wAdd],
      (hp 176 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.u,by
      change Bin.eval .add (a.reg 177) (word b q) = _
      rw [(hp 177 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.v,wAdd],by
      change Bin.eval .add (a.reg 180) (word b q) = _
      rw [(hp 180 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.acc,wAdd],
      (hp 181 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.prod,
      (hp 182 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.sum,
      (hp 186 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.hop,
      (hp 189 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.size,
      (hp 188 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.one⟩,by
        change Bin.eval .sub (a.reg 191) (a.reg 188) = _
        rw [(hp 191 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.packets,
          (hp 188 (by decide) (by decide) (by decide) (by decide) (by decide)).trans H.dot.one,
          wSub hnf (by omega)]
        rfl⟩
    have hRoom : Room b q (base+q) ul (vr+q) (acc+q) mt addTmp k stride n :=
      ⟨R.qFit,R.kFit,by omega,by omega,R.cell,by omega,by omega,huf,by omega,hmt,hat,
        by omega,by omega,by omega,by omega,hum,hua,by omega,by omega,R.ma⟩
    obtain ⟨t,he,ht,hAcc,hOut⟩ := ih hr hRoom
    have hex : Exec (code enc) s (ticks q k (n+1)) t := by
      rw [show ticks q k (n+1)=1+(PlaneDot.ticks q k+(bump q).length)+1+ticks q k n by
        simp only [ticks,bump,List.length_cons,List.length_nil]; ring]
      exact .more (H.packets ▸ wNonzero hnf (by omega)) (.seq ha (block_exec _ _)) he
    refine ⟨t,hex,?_,?_,?_⟩
    · intro x h₀ h₁ h₂
      unfold Outside at h₀
      rw [Nat.succ_mul] at h₀
      exact (ht x (by unfold Outside; omega) h₁ h₂).trans (hF x (by unfold Outside; omega) h₁ h₂)
    · rw [Nat.succ_mul,show acc+(n*q+q)=acc+q+n*q by omega]
      exact hAcc
    · intro p hp lane x y z hx hy hz
      by_cases hz0 : p=0
      · subst p
        simp only [Nat.zero_mul,Nat.add_zero] at hz hy ⊢
        have hNew := hA lane x y z hx hy hz
        exact enc_keep enc (by omega) (fun a ha₀ ha₁ => ht a (by unfold Outside; omega)
          (by unfold Outside; omega) (by unfold Outside; omega)) hNew
      · have hp' : p-1<n := by omega
        have hf : p*q=q+(p-1)*q := calc
          _ = ((p-1)+1)*q := congrArg (·*q) (by omega)
          _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
        have hpq := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hp)
        simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at hpq
        have hpq' := Nat.mul_le_mul_right q (show 1 ≤ p by omega)
        rw [Nat.one_mul] at hpq'
        have hx' (j : ℕ) (hj : j<k) :
            Enc (Image.codec enc) u (word b (ul+j*q)) lane (x j) := by
          have hJ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
          rw [Nat.succ_mul] at hJ
          exact enc_keep enc (by omega) (fun a h₀ h₁ => hF a
            (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)) (hx j hj)
        have hy' (j : ℕ) (hj : j<k) :
            Enc (Image.codec enc) u (word b (vr+j*stride+p*q)) lane (y j) := by
          have hJ := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hj)
          rw [Nat.succ_mul] at hJ
          exact enc_keep enc (by omega) (fun a h₀ h₁ => hF a
            (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)) (hy j hj)
        have hz' : Enc (Image.codec enc) u (word b (base+p*q)) lane z :=
          enc_keep enc (by omega) (fun a h₀ h₁ => hF a
            (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)) hz
        have hY (j : ℕ) (hj : j<k) :
            Enc (Image.codec enc) u (word b (vr+q+j*stride+(p-1)*q)) lane (y j) := by
          have eq := hy' j hj
          rw [hf] at eq
          rwa [show vr+q+j*stride+(p-1)*q=vr+j*stride+(q+(p-1)*q) by omega]
        have hZ : Enc (Image.codec enc) u (word b (base+q+(p-1)*q)) lane z := by
          rw [Nat.add_assoc,← hf]
          exact hz'
        rw [hf,← Nat.add_assoc]
        exact hOut (p-1) hp' lane x y z hx' hY hZ

end WMI.PivotCache.PlaneVRow

