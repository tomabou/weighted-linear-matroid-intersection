import WMI.SearchClinicWing

/-! # Sealing the two disjoint layouts by installing their dispatch words -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}

variable {γ γ' io : ℕ} {η time : ℝ} {P : Twin.Engines enc η γ γ'}
variable {Bk : Twin.Book K r n} {perm : Bool → Equiv.Perm (Fin (cols r n))}
variable {hb : 2^H≤b}

open WMI.Search.Build.Rebase.DynamicLayout WMI.PivotCache.TwinDual
variable {E : Type} {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c E E}
variable [DecidableEq E] [DecidableEq K]
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)}
variable {ρ : Equiv.Perm (Fin r)} {X : BandTwin.Shape A n}
variable {G : Grid b} {lo hi : ℕ} {δ : ℝ} {keys : ℕ → ℕ}
noncomputable section


set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

theorem sealed_exec (R : Roster P Bk perm s a H g)
    (ad : s.reg 92=word b addr) (left : s.reg 43=word b line)
    (fit : Coords b r n addr)
    (L : Foot P Bk perm π ρ X hb g a line addr lo hi time δ false s)
    (D : Foot P Bk perm π ρ X hb g a line addr lo hi time δ true s) :
    ∃ t, Exec header s 44 t ∧ Footprint P Bk perm π ρ X hb g a line addr lo hi time δ t ∧
      Parser.Frame s t addr 9 ∧ ∀ i, survives i → t.reg i=s.reg i := by
  have upper := fit.room.2
  unfold Foot at L D
  dsimp only at L D
  obtain ⟨t,run,out,fr,keep⟩ := header_exec ad left R.span R.lanes R.bits R.mapped.width
    R.mapped.ports.size L.record D.record
    (by change labels addr (cols r n) b r false=_;simp [labels])
    (by change labels addr (cols r n) b r true=_;simp [labels,half,Nat.add_assoc])
    rfl rfl (by omega)
  refine ⟨_,run,⟨out,?_⟩,fr,keep⟩
  intro side
  have F : Foot P Bk perm π ρ X hb g a line addr lo hi time δ side s := by
    cases side
    · exact L
    · exact D
  exact F.preserve fit (fun z hz => fr _ (.inr (within_span hz).1))

theorem Footprint.keep (F : Footprint P Bk perm π ρ X hb g a line addr lo hi time δ s)
    (I : Coords b r n addr)
    (fr : ∀ z : Word b, z.val<addr+headerStride r (cols r n) b → t.mem z=s.mem z) :
    Footprint P Bk perm π ρ X hb g a line addr lo hi time δ t := by
  have low := I.room.2
  have len : addr+9≤addr+headerStride r (cols r n) b := by unfold headerStride;omega
  exact ⟨Cross.write_frame F.1 (by change addr+9<2^b;omega)
    (fun z _ h => fr _ (by change z.val<addr+9 at h;omega)),
    fun side => (F.2 side).preserve I (fun z hz => fr _ (within_span hz).2)⟩

end
end WMI.Search.Build.Band.Clinic
