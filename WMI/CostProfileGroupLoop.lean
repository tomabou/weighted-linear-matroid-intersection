import WMI.CostProfileGroupStrip

/-! Exact clocked iterator over the active packed column groups. Native
registers hold the evolving offset and remaining packet count; proof
only uses that actual execution and frame of the supplied callback. -/
namespace WMI.Cost.ProfileDriver.Groups
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q H i h off rem cap last work : ℕ}
variable {g : Layout} {s t : State b}

structure Invariant (P : State b → Prop) : Prop where
  choose : ∀ {s t}, chosen s t → P s → P t
  bump : ∀ {s}, P s → P (execute bump s)

def Kernel (e : F ≃ Fin q) (g : Layout) (H i h cap last work fee : ℕ)
    (Y : Matrix (Fin (height h)) (Fin g.columns) F) (P : State b → Prop) (phi : Cmd) :=
  ∀ {s off rem}, Setup s off rem cap g.packets last g.lanes → off+rem=g.packets → 0<rem → P s →
    ∃ t n, Exec phi s n t ∧ n≤fee ∧ Setup t off rem cap g.packets last g.lanes ∧ P t ∧
      GroupFrame s t g q H i h off (min rem cap) work ∧
      Strip e g H i h Y t off (min rem cap)

theorem Strip.mem {e : F ≃ Fin q} {Y : Matrix (Fin (height h)) (Fin g.columns) F}
    {len : ℕ} (A : Strip e g H i h Y s off len) (m : t.mem=s.mem) :
    Strip e g H i h Y t off len := by
  intro row j hlo hhi lane hl sym
  unfold hit
  rw [m]
  exact A row j hlo hhi lane hl sym

theorem run (e : F ≃ Fin q) (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (P : State b → Prop) (J : Invariant P) (phi : Cmd) (fee : ℕ)
    (K : Kernel e g H i h cap last work fee Y P phi)
    (A : Cursor s off rem cap g.packets last g.lanes) (HP : P s)
    (D : Strip e g H i h Y s 0 off) (htot : off+rem=g.packets)
    (hcap : 0<cap) (capFit : cap<2^b) (totalFit : g.packets<2^b) (one : 1<2^b)
    (imageFit : imageAt g q H (2*i+1)+height h*rowWords g q≤workAt g q H)
    (workFit : workAt g q H<2^b) :
    ∃ t n, Exec (code phi) s n t ∧ n≤(fee+12)*Rows.parts rem cap+1 ∧
      Cursor t g.packets 0 cap g.packets last g.lanes ∧ P t ∧
      CoreFrame s t g q H i h work ∧ Strip e g H i h Y t 0 g.packets := by
  induction rem using Nat.strong_induction_on generalizing off s with
  | h rem ih =>
    by_cases rz : rem=0
    · subst rem
      have offEq : off=g.packets := by omega
      subst off
      exact ⟨s,1,.stop A.remains,by omega,A,HP,CoreFrame.refl,D⟩
    have hp : 0<rem := by omega
    let m := min rem cap
    have mPos : 0<m := lt_min hp hcap
    have mCap : m≤rem := min_le_left _ _
    have hrf : rem<2^b := by omega
    obtain ⟨u,a,hu,ha,AU,mem⟩ := choose_exec A capFit hrf one
    obtain ⟨v,k,he,hk,AV,VP,FV,SV⟩ := K AU htot hp (J.choose mem HP)
    let w := execute bump v
    have prev := strip_frame e (D.mem mem.2) FV (by omega) imageFit workFit
    have finished := (Strip.combine prev SV).mem (show w.mem=v.mem from rfl)
    have next := bump_cursor AV hrf
    have newTotal : off+m+(rem-m)=g.packets := by omega
    obtain ⟨t,n,ht,hn,zcur,zP,zF,zD⟩ :=
      ih (rem-m) (by omega) next (J.bump VP) finished newTotal
    have frame : CoreFrame s w g q H i h work := by
      intro a h₀ h₁
      change v.mem a=s.mem a
      exact ((FV.core (by omega)) a h₀ h₁).trans (congrFun mem.2 a)
    have hparts := Rows.parts_step hp hcap
    change Rows.parts rem cap = Rows.parts (rem-m) cap+1 at hparts
    refine ⟨t,_,.more (A.remains ▸ wNonzero hrf hp) (.seq hu (.seq he (block_exec bump v))) ht,
      ?_,zcur,zP,frame.trans zF,zD⟩
    rw [hparts,Nat.mul_add,Nat.mul_one]
    simp only [bump,List.length_cons,List.length_nil]
    omega

theorem complete (e : F ≃ Fin q) (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (P : State b → Prop) (J : Invariant P) (phi : Cmd) (fee : ℕ)
    (K : Kernel e g H i h cap last work fee Y P phi)
    (A : Cursor s 0 g.packets cap g.packets last g.lanes) (HP : P s)
    (hcap : 0<cap) (capFit : cap<2^b) (totalFit : g.packets<2^b) (one : 1<2^b)
    (imageFit : imageAt g q H (2*i+1)+height h*rowWords g q≤workAt g q H)
    (workFit : workAt g q H<2^b) :
    ∃ t n, Exec (code phi) s n t ∧
      n≤(fee+12)*Rows.parts g.packets cap+1 ∧
      Cursor t g.packets 0 cap g.packets last g.lanes ∧ P t ∧
      CoreFrame s t g q H i h work ∧ PackedMat e t g (imageAt g q H (2*i+1)) Y := by
  have empty : Strip e g H i h Y s 0 0 := by
    intro row j h jh
    exact False.elim (by omega)
  obtain ⟨t,n,h,nB,F,pay,fr,D⟩ :=
    run e Y P J phi fee K A HP empty (by omega) hcap capFit totalFit one imageFit workFit
  exact ⟨t,n,h,nB,F,pay,fr,D.finish⟩

end WMI.Cost.ProfileDriver.Groups

