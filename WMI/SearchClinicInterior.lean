import WMI.SearchClinicSeal

/-! # Full interior callback, including both price/serial/mask emitters -/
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


def recordAt (a r n b i : ℕ) := a+headerDelta r (cols r n)+i*headerStride r (cols r n) b

theorem record_low : head a r n≤recordAt a r n b i := by
  unfold head recordAt headerDelta;omega

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem interior (R : Roster P Bk perm s a H g)
    (V : View A π (VBank.Z P r n H perm) ρ Bk s a (P.cell n+5)
      (ReverseMirror.Place.map P n) (Cuts.total r) keys)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (aligned : Twin.Aligned π σ σ Bk A)
    (length : Cuts.total r≤2*cols r n)
    (idx : s.reg 35=word b i) (low : s.reg 40=word b j)
    (left : s.reg 43=word b line)
    (ord : j≤ i) (limit : i<Cuts.total r) (mono : Monotone keys)
    (fit : Coords b r n (recordAt a r n b i))
    (hb : 2^H≤b) (time δ : ℝ) :
    let addr := recordAt a r n b i
    let y (side : Bool) := BandTwin.first X side (keys j)-BandTwin.first X side (keys i)
    ∃ t k, Exec (inner q (enc 0).val) s k t ∧
      k≤640+Charge r H (y false)+Charge r H (y true) ∧
      Footprint P Bk perm π ρ X hb g a line addr (keys j) (keys i) time δ t ∧
      (∀ i : Reg, protectedPanel i → t.reg i=s.reg i) ∧
      ∀ z : Word b, z.val<addr ∨ addr+headerStride r (cols r n) b≤z.val → t.mem z=s.mem z := by
  intro addr y
  have under : head a r n≤addr := record_low
  have good : head a r n<2^b := by have : addr+105<2^b := fit.room.2;omega
  let z := execute appoint s
  obtain ⟨ad,keep⟩ := appoint_exec R idx
  have Z := R.keep (t:=z) (fun i hi => keep _ (.inr (.inr (.inr hi))))
  have view := V.keep (t:=z) aligned good length (fun _ _ => rfl)
  have I : z.reg 35=word b i := idx
  have J : z.reg 40=word b j := low
  have W : z.reg 43=word b line := left
  obtain ⟨u,m,go,le,F,pin,mem⟩ := wing_exec Z view T I J ad W ord limit mono fit under hb time δ false
  have U := Z.keep (t:=u) (fun i hi => pin _ (.inr (.inr hi)))
  have view' := view.keep (t:=u) aligned good length
    (fun w hw => mem _ (fun good => by have : addr+9≤w.val := (within_span good).1;omega))
  obtain ⟨v,h,go',le',D,pin',mem'⟩ := wing_exec U view' T
    ((pin 35 (by unfold fixedPanel;decide)).trans I) ((pin 40 (by unfold fixedPanel;decide)).trans J)
    ((pin 92 (by unfold fixedPanel;decide)).trans ad) ((pin 43 (by unfold fixedPanel;decide)).trans W)
    ord limit mono fit under hb time δ true
  have VF := F.preserve (t:=v) fit (fun w hw => mem' _ (opposite hw))
  have Y := U.keep (t:=v) (fun i hi => pin' _ (.inr (.inr hi)))
  have both (i : Reg) (hi : fixedPanel i) : v.reg i=z.reg i := (pin' i hi).trans (pin i hi)
  obtain ⟨t,sealedGo,out,fr,saved⟩ := sealed_exec Y
    ((both 92 (by unfold fixedPanel;decide)).trans ad) ((both 43 (by unfold fixedPanel;decide)).trans W)
    fit VF D
  refine ⟨_,_,.seq (block_exec appoint s) (.seq go (.seq go' sealedGo)),?_,out,?_,?_⟩
  · change 2+(m+(h+44))≤_
    change m≤238+Charge r H (y false) at le
    change h≤238+Charge r H (y true) at le'
    omega
  · intro i hi
    have fixed := byFixed _ hi
    exact (saved _ (byEmit _ fixed)).trans ((both i fixed).trans (keep i hi))
  · intro w hw
    have bound : 9≤headerStride r (cols r n) b := by unfold headerStride;omega
    have no (side : Bool) : ¬within addr r n b side w.val := by
      intro h
      have : addr+9≤w.val ∧ w.val<addr+headerStride r (cols r n) b := within_span h
      omega
    exact (fr w (by change w.val<addr ∨ addr+9≤w.val;omega)).trans ((mem' w (no true)).trans (mem w (no false)))

end
end WMI.Search.Build.Band.Clinic
