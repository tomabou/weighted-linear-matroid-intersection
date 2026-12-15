import WMI.SearchClinicSweep

/-! # Starting a real split traversal from the survey and sparse marks -/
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

variable {U : ℕ} {cs : List ℕ}
set_option maxRecDepth 5500
set_option maxHeartbeats 2400000


def pay (r n : ℕ) := 1024*cols r n*(planes r+1)+(1800+4*640)*n*((r+2).log2+1)^2

structure Guide (s : State b) (a r n H g : ℕ) : Prop where
  bits : s.reg 136=word b b
  lanes : s.reg 137=word b (2^H)
  depth : s.reg 138=word b H
  slab : s.reg 139=word b (PanelLease.slab (cols r n+b) g)
  span : s.reg 140=word b (PanelLease.extent (cols r n+b) g)
  dyad : s.reg 145=word b (2^((b-1).log2))
  base : s.reg 222=word b (a+headerDelta r (cols r n))
  stride : s.reg 223=word b (headerStride r (cols r n) b)

omit [DecidableEq K] in
theorem new_roster (Y : Guide s a r n H g)
    (old : Fields P Bk s H perm)
    (mapped : plan t (VBank.Z P r n H perm) a (Cuts.total r) (P.cell n+5)
      (ReverseMirror.Place.map P n))
    (fr : ∀ i, stable i → t.reg i=s.reg i) :
    Roster P Bk perm t a H g := by
  have E := mapped.ports
  obtain ⟨_,_,_,_,_,_,d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,d₉,d₀,e₁,e₂⟩ := old
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := Y
  refine ⟨mapped,
    ⟨E.rank,E.free,E.mask,E.column,E.basic,E.perm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rwa [fr _ (by unfold stable carried Machine.keep;decide)]

theorem carried_shield (i : Reg) (hi : Trials.shield i) : carriedPanel i := by
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold carriedPanel <;> decide

theorem execute_middle
    (R : Request A π (VBank.Z P r n H perm) ρ Bk σ σ s a (P.cell n+5)
      (ReverseMirror.Place.map P n) (Cuts.total r) G)
    (port : Entry s a r n (Cuts.total r) (P.cell n+5) ((VBank.Z P r n H perm).data false).map
      ((VBank.Z P r n H perm).data true).map (SlotsInit.index true r n)
      (ReverseMirror.Place.map P n) (SlotsInit.inv false r n))
    (old : Fields P Bk s H perm)
    (guide : Guide s a r n H g)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (height : G.height=Cuts.height r) (mono : Monotone G.cut)
    (lanes : planes r+1≤b) (room : a+count r (cols r n) b<2^b)
    (hb : 2^H≤b) (time δ : ℝ) (hr : 0<r) (hn : r≤n)
    (size : Sized G U d) (hs : Nav.Sweep.Start G s d) :
    ∃ t k, Exec (middle q (enc 0).val) s k t ∧ k≤pay r n ∧
      Zone Trials.shield (beginSlots a r n) (a+count r (cols r n) b) s t ∧
      (∀ i, carriedPanel i → stable i → t.reg i=s.reg i) ∧
      ∀ v : State b, (∀ z : Word b, z.val<a+count r (cols r n) b → v.mem z=t.mem z) →
        View A π (VBank.Z P r n H perm) ρ Bk v a (P.cell n+5)
          (ReverseMirror.Place.map P n) (Cuts.total r) G.cut ∧
        Complete P Bk perm π ρ X hb g a G d time δ v := by
  obtain ⟨u,m,go,price,mem,pins,L,V⟩ := phase_exec R port
  have hs' : Nav.Sweep.Start G u d :=
    ⟨(pins _ (by unfold stable carried Machine.keep;decide)).trans hs.root,
     (pins _ (by unfold stable carried Machine.keep;decide)).trans hs.stride,
     (pins _ (by unfold stable carried Machine.keep;decide)).trans hs.whole⟩
  obtain ⟨t,k,run,fee,keep,fr,panels⟩ := swept (new_roster guide old L pins) V T
    R.aligned R.length height mono R.room.big lanes room hb time δ hr hn size hs'
  have span : beginSlots a r n≤head a r n ∧ head a r n≤a+count r (cols r n) b := by
    unfold beginSlots head off count headerDelta;omega
  refine ⟨_,_,.seq go run,Nat.add_le_add (price.trans (phase_bound hr)) fee,
    ⟨?_,?_⟩,fun i hi st => (keep i hi).trans (pins i st),?_⟩
  · intro z hz
    exact (fr z (by omega)).trans (mem z (by omega))
  · intro i _ hi
    exact (keep i (carried_shield _ hi)).trans (pins i (keep_caps _ (.inr (.inr hi))))
  · intro v low
    exact ⟨V.keep R.aligned R.fit R.length
      (fun z hz => (low z (by omega)).trans (fr z (.inl hz))),panels v low⟩

end
end WMI.Search.Build.Band.Clinic
