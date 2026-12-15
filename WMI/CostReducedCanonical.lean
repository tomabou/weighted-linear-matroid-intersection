import WMI.CostReducedAxis
import WMI.SearchPriceCanonicalTrial
import WMI.SearchDynamicQueue
import WMI.SearchPriceWidthThreshold

/-! The compact coefficient is fixed from the canonical cap layouts.
There are no independently chosen per-cap invoice rates. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.Cost.Wide WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.Search.Build WMI.Search.Build.TrialRate WMI.Search.Build.Rebase
noncomputable section
variable {F : Type} [Field F] {Q : ℕ} {η : ℝ}
local instance decEqCanonical : DecidableEq F := Classical.decEq F
variable {e : F ≃ Fin Q} {g h : ℕ}

def CompactCanonical (B : Twin.Engines e η g h) (d qB cw y j w T gBox : ℕ)
    (pre left right : Cmd) (time : ℝ) : Prop :=
  ∀ {r n : ℕ} (a : Problem F r n) (_ha : a.admissible d), 2≤r → WideFull.Mode n r qB →
    let b := wordBits cw n
    ∀ (hb : 1<b) {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {i : ℕ}
      {m : Current a keep d (i+1)} {u s book perm f},
      keep.card≤r^2 → Budget m → u.q.cut=0 → Leaf B m lab hb (B.tier y) j u s book perm f →
      Register.Generic.Echo.Guard B 0 (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) u perm book s →
      ∀ t, Register.Generic.QueueStart B (VBank.Z B r keep.card 0 perm) s t →
        Nonempty (CanonicalTrial B u t (show 2^0≤b from Nat.le_of_lt hb) keep.card (s.reg 141).val
          (B.tier y) w T gBox (fun side => (book.cache side).history.length) pre left right time)

theorem canonical_provider (B : Twin.Engines e η g h) {d qB cw y j w T gBox : ℕ}
    {pre left right : Cmd} {time : ℝ} (Y : CompactCanonical B d qB cw y j w T gBox pre left right time) :
    CompactMeasuredProvider B d qB cw y j pre left right time (totalPreFactor cw T (compactStartup B w cw)) := by
  intro r n a ha rank wide b hb keep lab i m u s book perm f hk budget hc U guard t archive
  obtain ⟨C⟩ := Y a ha rank wide hb hk budget hc U guard t archive
  refine ⟨_,C.base,C.queue,fun _=>canonicalPre B w r keep.card _ T,C.launch,?_⟩
  have L := U.stamp.length
  have size : keep.card≤u.q.labels.length := by omega
  have rk := U.live.axes.room.old.rank
  have ambient : keep.card≤n := by simpa using (Finset.card_le_univ keep)
  exact C.compact rfl size ha.1 rk ambient hk le_rfl (fun side=>(U.slack side).le)

theorem queue_geometry {r n k cw gBox y : ℕ} (h : 0<r) (rk : r≤k) (kn : k≤n)
    (wide : 1<wordBits cw n)
    (W : minimumFactor (DynamicLayout.degree gBox y+2) 2≤cw) (hy : 1≤y) :
    let b := wordBits cw n
    let C := WMI.PivotCache.Seed.cols r k
    let N := C+b
    (k+2)^y+3*r+5+DynamicLayout.stride r C b N gBox*(r+1)≤Register.Generic.highQueue b ∧
      Register.Generic.highQueue b+DynamicLayout.mass r C<2^b := by
  intro b C N
  have hC : C≤(n+2)^2 := by unfold C Seed.cols;rw [pow_two];nlinarith
  have hw := (self_width_atLeast (DynamicLayout.degree gBox y+2) 2 cw W n C hC).1
  exact DynamicLayout.queue_bounds h rk (by unfold N C Seed.cols;omega)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _) wide hy hw

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

