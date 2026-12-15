import WMI.GXPreflightSupplier
import WMI.SearchPreflightSeal
import WMI.SearchClinicRoster

/-! Link the proved classifier ABI to the fixed two-sided imprint and
the ordinary interpreter's fixed entry instructions. -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.Search.Trials WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Lane
open WMI.PivotCache.Seed WMI.PivotCache.TwinDual
open WMI.PivotCache.Twin (Engines)
open WMI.Search.Build.Rebase WMI.Search.Build.Rebase.DynamicLayout
open WMI.Search.Build.Band WMI.Search.Gather WMI.Search.Build

variable {K E : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {b r n q γ γ' H ub bb U p arc queue lo w : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Stage c E E} {enc : K ≃ Fin q} {η : ℝ}
variable {P : Engines enc η γ γ'} {hb : 2^H≤b}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)} {ρ : Equiv.Perm (Fin r)}
variable {Bk : Twin.Book K r n} {perm : Shift r n}
variable {Z : TwinDual.Layout r n} {left right : Cmd}
variable {keys : ℕ→ℕ} {twins : ℕ→ℕ→Dual.Twin b} {middleFee : ℕ→ℕ}

def panels (q zeroIdx : ℕ) : Cmd := .seq (Clinic.middle q zeroIdx) epilogue

set_option maxHeartbeats 1800000 in
theorem sealed_panel
    (adr : ∀ δ i, (twins δ i).addr=arc+5+δ+headerDelta r (Keys r n)+i*headerStride r (Keys r n) b)
    (first : p+3*r=arc)
    (capFit : ∀ h, 0<h → h≤r → ∀ i, normal r A.q.labels.length h i<2^b)
    (mid :
      let D := physical r (Keys r n) (Window b r n) w (arc+5) keys twins
      let J := D.dynamic A lo p (arc+5) queue enc left right
        (fees (fun _ => cost P w r n b) (fun h => middleFee h+28))
      ∀ h, 0<h → h≤r → ∀ s : State b, Loaded P H hb w perm A Bk π σ ρ J p arc lo keys twins h s →
        ∃ t k, Exec (Clinic.middle q (enc 0).val) s k t ∧ k≤middleFee h ∧
          Zone Trials.shield (Clinic.beginSlots (entry b r n arc w h) r n) (D.pc (arc+5) h) s t ∧
          (∀ i, Clinic.carriedPanel i → Clinic.stable i → t.reg i=s.reg i) ∧
          (∀ v : State b, (∀ j : Word b, j.val<D.pc (arc+5) h → v.mem j=t.mem j) →
            (∀ i, Trials.shield i → v.reg i=t.reg i) →
            ResidentPlan P A π ρ Bk Z v (D.mobile (arc+5) h) left right
              (normal r A.q.labels.length h) H ub bb U (D.start (arc+5) h) (D.pc (arc+5) h))) :
    let D := physical r (Keys r n) (Window b r n) w (arc+5) keys twins
    let J := D.dynamic A lo p (arc+5) queue enc left right
      (fees (fun _ => cost P w r n b) (fun h => middleFee h+28))
    PanelPhase P A π ρ Bk Z D left right (panels q (enc 0).val) H ub bb U p (arc+5) queue lo
      (fun _ => cost P w r n b) (fun h => middleFee h+28)
      (Loaded P H hb w perm A Bk π σ ρ J p arc lo keys twins) := by
  intro D J h pos le s info
  obtain ⟨t,k,E,K,F,keep,plan⟩ := mid h pos le s info
  obtain ⟨rows,columns⟩ := info.dimensions
  have saved (i : Reg) (hi : i=36 ∨ i=37 ∨ i=39 ∨ i=140 ∨ i=155 ∨ i=158 ∨ i=90 ∨ i=91) :
      t.reg i=s.reg i := by
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply keep <;>
      first | unfold Clinic.carriedPanel; decide | unfold Clinic.stable Clinic.carried WMI.Search.Build.Band.Machine.keep; decide
  obtain ⟨v,go,fr,src,ini,res⟩ := seal_exec keys twins E info.anchor info.archive first rfl rows columns
    info.high (pos.trans_le le) info.leftCap info.rightCap (capFit h pos le) (info.directory adr) F saved plan
  exact ⟨v,k+28,go,Nat.add_le_add_right K _,fr,src,ini,res⟩

end WMI.PivotCache.Rebase.Register.Preflight
