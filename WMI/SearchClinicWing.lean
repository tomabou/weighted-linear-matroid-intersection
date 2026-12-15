import WMI.SearchClinicWithin

/-! # Measure and emit on one side, without mutable counters in its input -/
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

variable {idx : ℕ}
open WMI.Search.Build.Band.Machine


set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem wing_exec (R : Roster P Bk perm s a H g)
    (V : View A π (VBank.Z P r n H perm) ρ Bk s a (P.cell n+5)
      (ReverseMirror.Place.map P n) (Cuts.total r) keys)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (idx : s.reg 35=word b i) (low : s.reg 40=word b j)
    (ad : s.reg 92=word b addr) (left : s.reg 43=word b line)
    (ord : j≤ i) (limit : i<Cuts.total r) (mono : Monotone keys)
    (fit : Coords b r n addr) (bot : head a r n≤addr)
    (hb : 2^H≤b) (time δ : ℝ) (side : Bool) :
    ∃ t k, Exec (wing q (enc 0).val side) s k t ∧
      k≤238+Charge r H (BandTwin.first X side (keys j)-BandTwin.first X side (keys i)) ∧
      Foot P Bk perm π ρ X hb g a line addr (keys j) (keys i) time δ side t ∧
      (∀ i : Reg, fixedPanel i → t.reg i=s.reg i) ∧
      ∀ z : Word b, ¬within addr r n b side z.val → t.mem z=s.mem z := by
  let x := BandTwin.first X side (keys i)
  let y := BandTwin.first X side (keys j)-x
  let s' := execute (measure side) s
  obtain ⟨start,amount⟩ := measure_exec R V T idx low ord limit mono fit.room.1 side
  have keep (z : Reg) (hz : fixedPanel z) : s'.reg z=s.reg z := measure_keep z hz
  have R' := R.keep (t:=s') (fun z hz => keep _ (.inr (.inr hz)))
  have mark : Mark s' addr r (cols r n) H (cols r n+b) g line x y :=
    ⟨(keep 92 (by unfold fixedPanel;decide)).trans ad,
      (keep 43 (by unfold fixedPanel;decide)).trans left,R'.mapped.ports.size,
      R'.bits,R'.dyad,R'.lanes,R'.mapped.width,R'.slab,R'.span,start,amount⟩
  have upper := fit.room.2
  have bound : off a r n 99≤head a r n := by unfold off head;omega
  obtain ⟨tags,selectors,prices,active,ptr,tape⟩ := window_inputs R V
    (by omega) X side (keys j) (keys i)
  let B := field enc X side hb g line addr (keys j) (keys i) (Bk.cache side).history.length time δ
  obtain ⟨geo,gap,tailHigh⟩ := fit.panel X side enc hb g a line (keys j) (keys i)
    (Bk.cache side).history.length time δ
  have pin : Ports s' side tags selectors prices active (srcBase a r n side) := by
    obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := ptr
    refine ⟨(keep _ (by cases side <;> unfold fixedPanel <;> decide)).trans p₁,
      (keep _ (by cases side <;> unfold fixedPanel <;> decide)).trans p₂,
      (keep _ (by cases side <;> unfold fixedPanel <;> decide)).trans p₃,?_,
      (keep _ (by cases side <;> unfold fixedPanel <;> decide)).trans p₅⟩
    rw [keep 214 (by unfold fixedPanel;decide),keep 212 (by unfold fixedPanel;decide),
      keep 216 (by unfold fixedPanel;decide)]
    exact p₄
  have same : s'.mem=s.mem := rfl
  obtain ⟨t,k,run,le,done,regs,mem⟩ := imprint_exec
    (B:=B) (C:=B.slots) (charge:=B.loadCost)
    R'.data pin mark R'.depth R'.mapped.uniform rfl hb
    ((first_small X side _).trans_lt fit.room.1) rfl rfl geo
    (d:=off a r n 99) (xs:=offsetItems A π (VBank.Z P r n H perm) ρ side x)
    (fun j hj => (tape j hj).keep le_rfl (by omega) (fun z _ => congrFun same z)) (bound.trans bot) gap
  refine ⟨_,_,.seq (block_exec _ _) run,?_,done,
    fun z hz => (regs z (byEmit z hz)).trans (keep z hz),?_⟩
  · change 5+k≤238+Charge r H y
    change k≤233+Charge r H y at le
    omega
  · intro z hz
    apply Eq.trans _ (congrFun same _)
    apply mem z
    · by_contra! h
      exact hz (.inl h)
    · by_contra! h
      exact hz (.inr ⟨h.1,h.2.trans_le tailHigh⟩)

end
end WMI.Search.Build.Band.Clinic
