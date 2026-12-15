import WMI.SearchClinicActive
import WMI.SearchDynamicQueue

/-! Fits.high accounts for the entire subtree and its packet tail.
The cut values come from the actual sorted bounded tape. -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Search.Trials WMI.Search.Build.Rebase
open WMI.PivotCache.Seed
variable {b U base cap : ℕ} {D : Map b} {J : Job}

theorem capacity (fit : Fits D J U) (bd : J.base=base) (le : cap≤J.r)
    (inc : Monotone (D.mobile base cap).cut)
    (small : ∀ i<2^D.height, (D.mobile base cap).cut i<2^b) :
    Sized (D.mobile base cap) U (D.start base cap) ∧
    (D.mobile base cap).out (D.start base cap)≤J.queue := by
  have room := fit.high le
  rw [fit.order,bd,←mobile_out D base cap] at room
  refine ⟨⟨fit.gap,room.trans_lt fit.lease,fun _ _ xy _ => inc xy,?_⟩,
    (Nat.le_add_right _ _).trans room⟩
  exact small

theorem capacity_exp (fit : Fits D J U) (bd : J.base=base) (le : cap≤J.r)
    (inc : Monotone (D.mobile base cap).cut)
    (small : ∀ i<2^D.height, (D.mobile base cap).cut i<2^b)
    {W : ℕ} (disp : J.queue≤W) :
    Sized (D.mobile base cap) U (D.start base cap) ∧ (D.mobile base cap).out (D.start base cap)≤W :=
  let Q := capacity fit bd le inc small
  ⟨Q.1,Q.2.trans disp⟩

theorem capacity_canonical {K E : Type} [Field K] [DecidableEq E] [DecidableEq K]
    {r n q H g : ℕ} {D₀ D₁ : Matrix (Fin r) E K} {c : GX.Scale D₀ D₁}
    {A : GX.Net.Priority.Stage c E E} {X : BandTwin.Shape A n} {enc : K≃Fin q}
    {hb : 2^H≤b} {Bk : WMI.PivotCache.Twin.Book K r n} {keys : ℕ→ℕ} {time η : ℝ}
    (fit : Fits (layoutFor enc X hb Bk g base keys time η) J (DynamicLayout.mass r (cols r n)))
    (bd : J.base=base) (le : cap≤J.r)
    (inc : Monotone ((layoutFor enc X hb Bk g base keys time η).mobile base cap).cut)
    (small : ∀ i<Cuts.total r, ((layoutFor enc X hb Bk g base keys time η).mobile base cap).cut i<2^b) :
    let D := layoutFor enc X hb Bk g base keys time η
    Sized (D.mobile base cap) (DynamicLayout.mass r (cols r n)) (D.start base cap) ∧
    (D.mobile base cap).out (D.start base cap)≤J.queue :=
  capacity fit bd le inc small

theorem polynomial_displacement {r k C N g y : ℕ}
    (hr : 0<r) (rk : r≤k) (kN : k≤N) (C₀ : C≤N) (bits : b≤N)
    (dy : 1≤y) (live : cap≤r) (origin : base≤(k+2)^y+3*r+5) :
    base+DynamicLayout.stride r C b N g*cap+DynamicLayout.extent r C b N g≤
      (N+2)^DynamicLayout.degree g y := by
  let K := N+2
  let d := max (g+21) (y+2)
  let V := K^d
  have O : base≤V := origin.trans ((DynamicLayout.start_le hr rk kN dy).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have a := DynamicLayout.size_trials (g:=g) hr (rk.trans kN) C₀ bits
  have T : DynamicLayout.stride r C b N g*(r+1)≤V :=
    a.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have J : DynamicLayout.extent r C b N g≤DynamicLayout.stride r C b N g := by
    unfold DynamicLayout.stride
    omega
  have m := Nat.mul_le_mul_left (DynamicLayout.stride r C b N g) live
  rw [Nat.mul_succ] at T
  have G : base+DynamicLayout.stride r C b N g*cap+DynamicLayout.extent r C b N g≤2*V := by omega
  change _≤K^(d+1)
  rw [Nat.pow_succ]
  exact G.trans ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (by unfold K;omega)))

theorem displacement {K E : Type} [Field K] [DecidableEq E] [DecidableEq K]
    {r n q H g y exp : ℕ} {D₀ D₁ : Matrix (Fin r) E K} {c : GX.Scale D₀ D₁}
    {A : GX.Net.Priority.Stage c E E} {X : BandTwin.Shape A n} {enc : K≃Fin q}
    {hb : 2^H≤b} {Bk : WMI.PivotCache.Twin.Book K r n} {keys : ℕ→ℕ} {time η : ℝ}
    (hr : 0<r) (hn : r≤n) (dy : 1≤y) (live : cap≤r)
    (origin : base≤(n+2)^y+3*r+5)
    (degree : DynamicLayout.degree g y≤exp) :
    let D := layoutFor enc X hb Bk g base keys time η
    (D.mobile base cap).out (D.start base cap)≤(cols r n+b+2)^exp := by
  intro D
  have E : D.extent=DynamicLayout.extent r (cols r n) b (cols r n+b) g :=
    DynamicLayout.extent_eq r (cols r n) (cols r n+b) g base keys _
  rw [mobile_out,E]
  change base+DynamicLayout.stride r (cols r n) b (cols r n+b) g*cap+
    DynamicLayout.extent r (cols r n) b (cols r n+b) g≤(cols r n+b+2)^exp
  have nn : n≤cols r n+b := by unfold cols;omega
  exact (polynomial_displacement hr hn nn (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    dy live origin).trans (Nat.pow_le_pow_right (by omega) degree)

/-- The extra one-word selector track fits alongside all price planes;
this needs original word width, not the retained dyadic lane count. -/
theorem price_planes {r n b : ℕ} (rank : r≤n)
    (width : WMI.Contract.wordBits 7 n≤b) :
    GX.Net.Lane.planes r+1≤b := by
  let L := WMI.RAM.logUnit n
  have poly : 5*r+1≤8*(n+2) := by omega
  have fitNat : n+2<2^L := Nat.lt_log2_self
  have fit : 5*r+1<2^(L+3) := by
    rw [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm (2^L) 8]
    exact poly.trans_lt (Nat.mul_lt_mul_of_pos_left fitNat (by decide))
  have logs := (Nat.log2_lt (by omega : 5*r+1≠0)).mpr fit
  have L2 : 2≤L := by
    change 2≤(n+2).log2+1
    have tt := (Nat.le_log2 (by omega : n+2≠0)).mpr (show (2:ℕ)^1≤n+2 by simp)
    omega
  change 7*L≤b at width
  unfold GX.Net.Lane.planes
  omega

theorem native_controls {r n b : ℕ} (rank : r≤n)
    (width : WMI.Contract.wordBits 7 n≤b) :
    1<b ∧ 30<2^b ∧ GX.Net.Lane.planes r+1≤b := by
  have pos : 1≤WMI.RAM.logUnit n := by unfold WMI.RAM.logUnit;omega
  have s := Nat.mul_le_mul_left 7 pos
  change 7*WMI.RAM.logUnit n≤b at width
  have big : 5≤b := by omega
  exact ⟨by omega,(by decide : 30<2^5).trans_le (Nat.pow_le_pow_right (by decide) big),
    price_planes rank width⟩

end WMI.Search.Build.Band.Clinic
