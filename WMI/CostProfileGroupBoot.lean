import WMI.CostProfileGroupLoop

/-! The physical grouped driver computes the power-sized packet cap,
the actual final active lane count and initial cursor from its native
header. No per-input group widths or number of groups are supplied. -/
namespace WMI.Cost.ProfileDriver.Groups
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q H i h hbits p0 src work : ℕ} {g : Layout}
variable {s : State b}

def lastLanes (g : Layout) := g.columns-(g.packets-1)*g.lanes

def bootGroup : List Op :=
  [.lit 189 1,.lit 180 0,.mov 183 233,.mov 185 233,.mov 187 234,
   .alu .sub 186 233 189,.alu .mul 186 186 234,.alu .sub 186 235 186,.lit 184 1]

def powerOps (C : ℕ) : List Op := List.replicate C (.alu .mul 184 184 176)

def prelude (C : ℕ) : Cmd := Cmd.seq (block bootGroup) (block (powerOps C))

def drive (C : ℕ) (phi : Cmd) := Cmd.seq (prelude C) (code phi)

theorem count_nonempty (g : Layout) (hP : g.packets=Rows.parts g.columns g.lanes)
    (hn : 0 < g.columns) (hL : 0 < g.lanes) :
    0<g.packets ∧ (g.packets-1)*g.lanes<g.columns ∧
      g.columns≤g.packets*g.lanes ∧ 0<lastLanes g ∧ lastLanes g≤g.lanes := by
  have ht := parts_enough g.columns g.lanes hL
  rw [←hP] at ht
  have nonempty : 0<g.packets := by
    by_contra! h
    rw [show g.packets=0 by omega,Nat.zero_mul] at ht
    omega
  have low : g.packets*g.lanes≤g.columns+g.lanes-1 := by
    rw [hP,Rows.parts]
    exact Nat.div_mul_le_self _ _
  have step : (g.packets-1)*g.lanes+g.lanes=g.packets*g.lanes := by
    rw [←show (g.packets-1+1)*g.lanes=(g.packets-1)*g.lanes+g.lanes by rw [Nat.add_mul,Nat.one_mul],
      show g.packets-1+1=g.packets by omega]
  unfold lastLanes
  exact ⟨nonempty,by omega,ht,by omega,by omega⟩

theorem final_activity (g : Layout) {j lane : ℕ}
    (hP : g.packets=Rows.parts g.columns g.lanes)
    (hn : 0 < g.columns) (hL : 0 < g.lanes) (hp : j<g.packets) (hl : lane<g.lanes) :
    j*g.lanes+lane<g.columns ↔ j+1<g.packets ∨ lane<lastLanes g := by
  obtain ⟨hpos,hlo,hhi,h₁,h₂⟩ := count_nonempty g hP hn hL
  by_cases hf : j+1<g.packets
  · have hm := Nat.mul_le_mul_right g.lanes (show j+1≤g.packets-1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    simp [hf,show j*g.lanes+lane<g.columns by omega]
  · have hEq : j=g.packets-1 := by omega
    rw [hEq]
    unfold lastLanes
    simpa [show ¬g.packets-1+1<g.packets by omega] using
      (show (g.packets-1)*g.lanes+lane<g.columns ↔ lane<g.columns-(g.packets-1)*g.lanes by omega)

theorem boot_cursor (Hh : Header g s) (hp : g.packets<2^b) (hn : g.columns<2^b)
    (hLo : (g.packets-1)*g.lanes<g.columns) (hpos : 0<g.packets) :
    Cursor (execute bootGroup s) 0 g.packets 1 g.packets (lastLanes g) g.lanes := by
  refine ⟨rfl,Hh.packets,rfl,Hh.packets,?_,Hh.lanes,rfl⟩
  change Bin.eval .sub (s.reg 235) (Bin.eval .mul
    (Bin.eval .sub (s.reg 233) (word b 1)) (s.reg 234)) = _
  rw [Hh.width,Hh.packets,Hh.lanes,wSub hp hpos,wMul,wSub hn hLo.le]
  rfl

theorem power_cursor {cap : ℕ} (A : Cursor s 0 g.packets cap g.packets (lastLanes g) g.lanes)
    (P : s.reg 176=word b (2^h)) (C : ℕ) :
    Cursor (execute (powerOps C) s) 0 g.packets (cap*(2^h)^C) g.packets (lastLanes g) g.lanes ∧
      (execute (powerOps C) s).reg 176=word b (2^h) ∧
      (execute (powerOps C) s).mem=s.mem := by
  induction C generalizing s cap with
  | zero =>
    refine ⟨?_,P,rfl⟩
    simpa [powerOps] using A
  | succ C ih =>
    let u := (Op.alu .mul 184 184 176).exec s
    have Au : Cursor u 0 g.packets (cap*2^h) g.packets (lastLanes g) g.lanes :=
      ⟨A.offset,A.remains,by
        change Bin.eval .mul (s.reg 184) (s.reg 176)=word b (cap*2^h)
        rw [A.cap,P,wMul],A.total,A.last,A.lanes,A.one⟩
    have Pu : u.reg 176=word b (2^h) := P
    have B := ih Au Pu
    rw [show cap*(2^h)^(C+1)=(cap*2^h)*(2^h)^C by rw [pow_succ];ac_rfl]
    change Cursor (execute (powerOps C) u) 0 g.packets ((cap*2^h)*(2^h)^C) g.packets (lastLanes g) g.lanes ∧
      (execute (powerOps C) u).reg 176=word b (2^h) ∧ (execute (powerOps C) u).mem=s.mem
    exact B

theorem prelude_exec (Hh : Header g s) (hp : g.packets<2^b) (hn : g.columns<2^b)
    (hLo : (g.packets-1)*g.lanes<g.columns) (hpos : 0<g.packets)
    (P : s.reg 176=word b (2^h)) (C : ℕ) :
    ∃ t, Exec (prelude C) s (9+C) t ∧
      Cursor t 0 g.packets ((2^h)^C) g.packets (lastLanes g) g.lanes ∧ t.mem=s.mem := by
  let u := execute bootGroup s
  let v := execute (powerOps C) u
  obtain ⟨A,h176,mem⟩ := power_cursor (boot_cursor Hh hp hn hLo hpos) (show u.reg 176=_ from P) C
  refine ⟨v,?_,by simpa only [Nat.one_mul] using A,mem⟩
  simpa [v,powerOps,bootGroup,prelude] using
    (Exec.seq (block_exec bootGroup s) (block_exec (powerOps C) u))

theorem prelude_saved (C : ℕ) (z : Reg) (hz : z.val<180 ∨ 189<z.val) :
    Rows.saves z (prelude C) = true := by
  have ne (r : Reg) (hr : 180≤r.val ∧ r.val≤189) : z≠r :=
    fun E => by rw [E] at hz;omega
  have H : Rows.saves z (block (powerOps C)) = true := by
    induction C with
    | zero => rfl
    | succ C ih =>
      change Rows.saves z (.seq (.op (.alu .mul 184 184 176)) (block (powerOps C))) = true
      simp [Rows.saves,Rows.silent,ne 184 (by decide),ih]
  simp [prelude,bootGroup,block,Rows.saves,Rows.silent,H,
    ne 180 (by decide),ne 183 (by decide),ne 184 (by decide),ne 185 (by decide),
    ne 186 (by decide),ne 187 (by decide),ne 189 (by decide)]

/-- One pad-cap computation and one charged iteration checkout per
actual group. The final resident matrix is not an assumption. -/
theorem drive_exec (e : F ≃ Fin q) (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (P : State b → Prop) (J : Invariant P) (phi : Cmd) (fee C : ℕ)
    (K : Kernel e g H i h ((2^h)^C) (lastLanes g) work fee Y P phi)
    (A : Addresses s g q H i h src) (Hh : Header g s)
    (hPI : ∀ t, Exec (prelude C) s (9+C) t → P t)
    (hP : g.packets=Rows.parts g.columns g.lanes) (hn : 0 < g.columns) (hL : 0 < g.lanes)
    (totalFit : g.packets<2^b) (colsFit : g.columns<2^b) (one : 1<2^b)
    (capFit : (2^h)^C<2^b)
    (imageFit : imageAt g q H (2*i+1)+height h*rowWords g q≤workAt g q H)
    (workFit : workAt g q H<2^b) :
    ∃ t n, Exec (drive C phi) s n t ∧ n≤(fee+12)*Rows.parts g.packets ((2^h)^C)+C+10 ∧
      P t ∧ CoreFrame s t g q H i h work ∧ PackedMat e t g (imageAt g q H (2*i+1)) Y := by
  obtain ⟨pp,lo,hi,lastPos,lastFit⟩ := count_nonempty g hP hn hL
  obtain ⟨u,hu,AU,um⟩ := prelude_exec Hh totalFit colsFit lo pp A.height C
  have capPos : 0<(2^h)^C := Nat.pow_pos (Nat.two_pow_pos h)
  obtain ⟨t,n,hT,hn,Ct,TP,fr,YT⟩ := complete e Y P J phi fee K AU (hPI u hu) capPos capFit totalFit one imageFit workFit
  exact ⟨t,_,.seq hu hT,by omega,TP,fun z h₁ h₂ => (fr z h₁ h₂).trans (congrFun um z),YT⟩

end WMI.Cost.ProfileDriver.Groups

