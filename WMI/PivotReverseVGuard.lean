import WMI.PivotReverseVNative
import WMI.CostLedger
import WMI.PivotMaybeFlush

/-! Optional Vᵀ upkeep follows a real numerical pivot + eager-flush decision.
A flush resets the saved count to zero, so the dormant transpose slab can
be left untouched; the machine branches on that real saved count. -/
namespace WMI.PivotCache.ReverseV
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H d g N : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {s t : State b} {hb : 2^H≤b}
  {o : Outer F r n}

theorem scan_saves (q : ℕ) (z : Reg) (hz : z.val<108 ∨ 128<z.val) :
    Rows.saves z (scanCode q)=true := by
  have N (a : Reg) (h : 108≤a.val ∧ a.val≤128) : z≠a := by intro eq;subst z;omega
  have tr : Rows.saves z (planeCode 0 q)=true := by
    exact plane_saves _ _ _ (hz.imp (fun h => by omega) (fun h => Or.inr (by omega)))
  simp [scanCode,beforeRow,afterRow,Rows.saves,Rows.silent,block,tr,N 108 (by decide),
    N 109 (by decide),N 116 (by decide),N 121 (by decide),N 125 (by decide),N 126 (by decide)]

theorem live_saves (q : ℕ) (z : Reg) (hz : z.val<108 ∨ 128<z.val) :
    Rows.saves z (liveCode q)=true := by
  have N (a : Reg) (h : 108≤a.val ∧ a.val≤128) : z≠a := by intro eq;subst z;omega
  simp [liveCode,nativePrep,code,prep,Rows.saves,Rows.silent,block,scan_saves q z hz,
    N 118 (by decide),N 119 (by decide),N 120 (by decide),N 121 (by decide),N 122 (by decide),
    N 123 (by decide),N 124 (by decide),N 125 (by decide),N 126 (by decide),N 127 (by decide),N 128 (by decide)]

def maybe (q g : ℕ) :=
  Cmd.seq (block (Bank.restore g)) (.branch 85 (liveCode q) .skip)

def afterBill (q g n : ℕ) := g+45+ticks q n

theorem maybe_exec (U : Bank.Suspended e (Bank.afterLimit (C.push o)) s (Nat.two_pow_pos H) hb g N)
    (head : Bank.Header s N) (A : NativePort s d H) (fit : C.history.length+1<2^b) (hr : r+2^H<2^b)
    (cap : C.history.length≤r) (O : Image e C s d H hb)
    (Nfit : n<2^b) (hi : Bank.top (Bank.raw g N) q r n (2^H)≤d)
    (Dfit : d+(C.history.length/(2^H))*q+n*stride r q H≤2^b)
    (prog : (maybe q g).span<2^b) :
    ∃ t k, Exec (maybe q g) s k t ∧ RAM.run (compile (maybe q g)) (k+1) (word b 0) s=some t ∧
      k≤afterBill q g n ∧ Bank.Suspended e (Bank.afterLimit (C.push o)) t (Nat.two_pow_pos H) hb g N ∧
      Image e (Bank.afterLimit (C.push o)) t d H hb ∧ Bank.Controls s t ∧
      Gather.RectFrame s t (d+(C.history.length/(2^H))*q) (stride r q H) n q := by
  obtain ⟨v,ex,vm,M,vr⟩ := Bank.resume U head
  have V : NativePort v d H :=
    ⟨(vr 240 (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.destination,
      (vr 241 (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.depth⟩
  have old : Image e C v d H hb := by
    intro j i z
    rw [hit,vm]
    exact O j i z
  have cv := Bank.controls_resume vr
  by_cases full : (C.push o).history.length=blockSize r
  · have v0 : v.reg 85=word b 0 := by
      simpa [Bank.afterLimit,full] using M.ready.packed.active
    have G : Exec (maybe q g) s (g+33) v := by
      rw [show g+33=(g+32)+1 by omega]
      exact .seq ex (.no v0 .skip)
    have count : (Bank.afterLimit (C.push o)).history.length=0 := by simp [Bank.afterLimit,full]
    exact ⟨v,_,G,G.run_compile prog,by unfold afterBill;omega,
      U.frame (fun a _ _ => congrFun vm a),empty count,cv,fun a _ => congrFun vm a⟩
  · have C' : Bank.afterLimit (C.push o)=C.push o := by simp [Bank.afterLimit,full]
    have M' : Bank.Live e (C.push o) v (Nat.two_pow_pos H) hb (Bank.raw g N) := C' ▸ M
    have rb := live M' V fit hr cap old (native_room M' Nfit hi Dfit)
    obtain ⟨t,tR,tI,tF⟩ := rb
    have nz : v.reg 85≠word b 0 := by
      rw [M'.ready.packed.active,show (C.push o).history.length=C.history.length+1 by simp [Cache.push]]
      exact wNonzero fit (by omega)
    have G : Exec (maybe q g) s (afterBill q g n) t := by
      rw [show afterBill q g n=(g+32)+(1+(11+ticks q n)+1) by unfold afterBill;omega]
      exact .seq ex (.yes nz tR)
    have F : Gather.RectFrame s t (d+(C.history.length/(2^H))*q) (stride r q H) n q :=
      fun a ha => (tF a ha).trans (congrFun vm a)
    refine ⟨t,_,G,G.run_compile prog,le_rfl,U.frame (fun a _ ha => F a (fun j _ => Or.inl (by omega))),
      C'.symm ▸ tI,?_,F⟩
    intro z hz
    have h : z.val<108 ∨ 128<z.val := by
      simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide
    exact (Rows.saved tR z (live_saves q z h)).trans (cv z hz)

theorem bill {r n g H cdeg : ℕ} (q : ℕ) (A : Paths r)
    (hn : 0<n) (hl : ((2:ℕ)^H:ℝ)≤Real.sqrt r) (hg : g+54≤cdeg) :
    (A.pivots:ℝ)*afterBill q g n*((2:ℕ)^H:ℝ)≤
      12*((cdeg+12*q+10:ℕ):ℝ)*n*r*Real.sqrt r*logCharge r := by
  have c : afterBill q g n≤(cdeg+12*q+10)*n := by
    unfold afterBill ticks
    rw [show (cdeg+12*q+10)*n=cdeg*n+(12*q+10)*n by ring]
    have t := Nat.le_mul_of_pos_right cdeg hn
    omega
  have c' : (afterBill q g n:ℝ)≤((cdeg+12*q+10:ℕ):ℝ)*n := by exact_mod_cast c
  have a : (A.pivots:ℝ)≤12*r*logCharge r := A.pivots_le
  calc
    _ ≤ (12*r*logCharge r)*(((cdeg+12*q+10:ℕ):ℝ)*n)*Real.sqrt r := by
      have hp : 0≤logCharge r := (logCharge_ge r).trans' (by norm_num)
      gcongr
    _ = _ := by ring

end WMI.PivotCache.ReverseV
