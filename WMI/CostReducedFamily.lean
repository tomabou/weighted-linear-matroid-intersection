import WMI.CostReducedEchoRoom
import WMI.CostReducedEchoCoarse
import WMI.CostReducedWiden

/-! Exact compact kernel for the unified polylog Word-RAM proof.
Once the native search supplier and its measured per-epoch polynomial
are present, the real retained instance is solved from the original
cold image to real lifted labels. All compact capacities and prices
are checked using original input n, never a new ranking problem. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
noncomputable section
variable {F : Type} [Field F] {Q : ℕ} {η : ℝ}
local instance decEqFamily : DecidableEq F := Classical.decEq F

theorem compact_family (e : F ≃ Fin Q) (g h : ℕ) :
    ∃ cw cv, ∀ {b r n d C qB y j ρW p MC : ℕ} {a : Problem F r n}
      (B : Twin.Engines e η g h) (ha : a.admissible d) (_hβ : 0≤η) (_hη : η≤1)
      (_rank : 2≤r) (_wide : WideFull.Mode n r qB) (hb : 1<b) (_qfit : Q≤b)
      (_W₀ : b=wordBits C n) (_hc : cw≤C) (_hv : cv≤C) (_hw : ∀ x, B.cw x≤C)
      (_hg : 9≤g) (_hy : 3≤y) (_deg₀ : B.reserve+3≤qB+4)
      (_deg₁ : B.tier (Q+25)≤qB+4) (_deg₂ : SortedStep.slot B+3≤qB+4)
      (_range : Rebase.Range r n d b) (_jR : 3≤ρW) (_p₀ : 1≤p)
      (_hdeg : 2*ρW≤qB) (K : ℕ→ℝ) (N : ℝ) (_N₀ : 0≤N)
      (_k₀ : ∀ k, r≤k → k≤r^2 → 0≤K k)
      (_bounds : ∀ k, r≤k → k≤r^2 → K k≤N*selectTower r k b ρW p)
      (M : ℕ) (_MC₀ : selectC B (B.tier y) j N≤M)
      (setup left right : Cmd)
      (_enterText : (Cold.Enter.code B).span<2^b)
      (_text : (ScaleLoop.program (echoLap B (B.tier y) j setup left right) (flushCompact B)).span<2^b)
      (_lapText : (Register.Generic.Echo.period B (Register.Generic.highProbe setup left right)).span<2^b)
      (_coldText : (WMI.PivotCache.TwinDual.Cold.code Q g h 8).span<2^b)
      (_mirrorText : (ReverseMirror.Place.boot B).span<2^b)
      (_search : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {i : ℕ}
        {m : Current a keep d (i+1)} {u s book perm f},
        keep.card≤r^2 → Budget m → u.q.cut=0 → Leaf B m lab hb (B.tier y) j u s book perm f →
        Register.Generic.Echo.Guard B 0 (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) u perm book s →
        Register.Generic.HighWork B (VBank.Z B r keep.card 0 perm) u s setup left right (B.tier y) (K keep.card))
      (_C₀ : 102*M*2^ρW*(C+1)^p+overheadRate B≤MC),
      Nonempty (Enough.Kernel e ha b
        (scaleCode B (compactEcho B (B.tier y) j setup left right (Register.Generic.Echo.orient B)))
        η (WMI.Cost.UnifiedPoly.compactTariff MC (2*ρW) (p+1) n r)) := by
  obtain ⟨cw,cv,build⟩ := compact_kernel (η:=η) e g h
  refine ⟨cw,cv,?_⟩
  intro b r n d W qB y j ρW p MC a B ha hη hη' rank wide hb qfit
    wb hc hv hw hg hy deg₀ deg₁ deg₂ range jR p₀ hdeg K N N₀ k₀ bounds M MC₀
    setup left right enterText text lapText coldText mirrorText search C₀
  have W₁ : 1≤W := by
    by_contra! k
    have k' : W=0 := by omega
    rw [wb,k',wordBits,Nat.zero_mul] at hb
    omega
  have Lw : logUnit n≤b := by rw [wb];exact Nat.le_mul_of_pos_left _ (by omega)
  have logR : logUnit r≤logUnit n := by
    simpa only [wordBits,Nat.one_mul,logUnit] using (wordBits_reduce (cw:=1) (C:=1) ha.2.1 le_rfl)
  have Lr : logUnit r≤b := logR.trans Lw
  have qpos : 0<Q := (Nat.zero_le (e 0).val).trans_lt (e 0).isLt
  let rate := WMI.Cost.UnifiedPoly.compactTariff MC (2*ρW) (p+1) n r
  let sigma := fun k=>selectC B (B.tier y) j N*selectTower r k b ρW p
  have clocks (k : ℕ) (rk : r≤k) (hk : k≤r^2) :
      EchoRates B r k b (B.tier y) j η (K k) (sigma k) (rate-overheadRate B) := by
    have R := echo_rates_coarse (B:=B) (ρ:=η) (y:=B.tier y) (j:=j) ha.1 rk hη' Lr jR p₀ (k₀ k rk hk) N₀ (bounds k rk hk)
    have add : sigma k≤(M:ℝ)*((k+r+1:ℕ):ℝ)^ρW*((b+1:ℕ):ℝ)^p := by
      unfold sigma selectTower w
      have h := mul_le_mul_of_nonneg_right MC₀ (show 0≤((k+r+1:ℕ):ℝ)^ρW*((b+1:ℕ):ℝ)^p by positivity)
      linarith only [h]
    have h₀ := rate_lift (n:=n) (r:=r) (b:=b) (h:=overheadRate B) rank ha.2.1 hk wb add
    have h₂ : 102*L r*(sigma k)+overheadRate B≤rate :=
      by
        refine h₀.trans (mul_le_mul_of_nonneg_right ?_ (by have := L_pos n;positivity))
        exact_mod_cast C₀
    exact ⟨R.rates,R.nonneg,R.flush,R.last,R.start,by linarith only [h₂]⟩
  have I := compiled_echo_inner (hb:=hb) (B:=B) (cut:=0) (j:=j)
    (K:=K) (σ:=sigma) ha range
    (fun k rk hk=>echo_room_wide rank rk hk wide wb hw W₁ hy deg₀ deg₁ deg₂)
    clocks text lapText coldText mirrorText search
  have result := build B ha hb qfit range η (rate-overheadRate B) hη _ I
    (by
      intro keep lab P G s rk image
      have kn : keep.card≤n := by simpa using (Finset.card_le_univ keep)
      have cw₀ : wordBits cw keep.card≤b := wb.symm ▸ wordBits_reduce kn hc
      have cv₀ : wordBits cv keep.card≤b := wb.symm ▸ wordBits_reduce kn hv
      exact room_of_wide image rank rk wide (by omega) hg qpos (qfit.trans_lt Nat.lt_two_pow_self)
        hb cw₀ cv₀ enterText)
  simpa only [sub_add_cancel] using result

end
end WMI.Cost.WideOuter.Reduced.Lifecycle



