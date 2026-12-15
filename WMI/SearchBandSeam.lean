import WMI.SearchBandLease

/-! Numerical seam of the fixed twin crossing in the actual recursive
grid. Only its nine header words remain an instruction-level emission
premise. Both panel limits are sharp physical lease endpoints. -/
namespace WMI.Search.Build.BandTwin
open WMI.RAM WMI.Packed WMI.GX.Net WMI.GX.Net.Lane WMI.Search.Trials
open WMI.Search.Gather WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Search.Build.Rebase
open WMI.Search.Build.Rebase.DynamicLayout PanelLease
open WMI.PivotCache.Seed
noncomputable section
variable {K E F₀ F₁ : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {r n b q H g base u h j p m : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : GX.Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

theorem layout_seam (X : Shape A n) (enc : K≃Fin q) (hb : 2^H≤b)
    (keys : ℕ→ℕ) (hist : Bool→ℕ) (time η : ℝ)
    (loc : let D := layout X enc hb g base keys hist time η
      PlaceAt (D.mobile base u) (D.start base u) (h+1) j p)
    (massOk : m≤DynamicLayout.mass r (cols r n)) :
    let D := layout X enc hb g base keys hist time η
    let G := D.mobile base u
    let d := D.start base u
    let T := G.twin (j+2^h)
    let L := leftBase G p h
    let N := cols r n+b
    T.addr+9≤d ∧ L≤T.fst.mask ∧ T.cut≤T.snd.mask ∧
    L≤T.cut ∧ T.cut≤outBase G p h ∧
    2*(m+T.fst.slots.k*b+T.snd.slots.k*b)+G.offset≤G.step ∧
    PanelLease.finish L N g=T.cut ∧ PanelLease.finish T.cut N g=outBase G p h := by
  intro D G d T L N
  let C := cols r n
  let i := j+2^h
  let a := addr r C b base (D.stride*u) i
  let extra := PanelLease.extent N g
  let F := makePanel enc X false hb g L (a+105) (G.cut j) (G.cut i) (hist false) time η
  let S := makePanel enc X true hb g (L+extra) (a+105+recOffset r C b)
      (G.cut j) (G.cut i) (hist true) time η
  have same : T=⟨a,L+extra,F,S⟩ :=
    layout_at X enc hb g base keys hist time η u h j p loc
  have timeRoom : i<Cuts.total r := by
    have upper := loc.between.1
    change j+2^(h+1)≤2^Cuts.height r at upper
    unfold i Cuts.total
    rw [Nat.pow_succ] at upper
    have H : 0<(2:ℕ)^h := Nat.two_pow_pos _
    omega
  have ad := header_in r C b base (D.stride*u) i timeRoom
  have atRoom : a+headerStride r C b+200≤d := by
    change _≤base+(D.stride*u)+DynamicLayout.count r C b+DynamicLayout.dist r
    exact ad.trans (Nat.le_add_right _ _)
  have stepEq : G.step=DynamicLayout.step r C b N g := rfl
  have offsetEq : G.offset=2*extra := rfl
  have outEq : outBase G p h=L+2*extra := by
    unfold outBase middle L leftBase
    rw [offsetEq]
  have lowerF : L≤F.mask := Nat.le_add_right _ _
  have lowerS : L+extra≤S.mask := Nat.le_add_right _ _
  have Fk : F.slots.k≤C :=
    (Rows.parts_le (Nat.two_pow_pos H)).trans ((Nat.sub_le _ _).trans Band.first_le)
  have Sk : S.slots.k≤r :=
    (Rows.parts_le (Nat.two_pow_pos H)).trans ((Nat.sub_le _ _).trans Band.first_le)
  have sizeRank : r≤C := by unfold C WMI.PivotCache.Seed.cols;omega
  have fee0 := Nat.mul_le_mul_right b Fk
  have fee1 := Nat.mul_le_mul_right b (Sk.trans sizeRank)
  rw [same]
  change a+9≤d ∧ L≤F.mask ∧ L+extra≤S.mask ∧ L≤L+extra ∧
    L+extra≤outBase G p h ∧ 2*(m+F.slots.k*b+S.slots.k*b)+G.offset≤G.step ∧
    PanelLease.finish L N g=L+extra ∧ PanelLease.finish (L+extra) N g=outBase G p h
  refine ⟨by omega,lowerF,lowerS,by omega,by omega,?_,rfl,?_⟩
  · rw [stepEq,offsetEq]
    unfold DynamicLayout.step DynamicLayout.offset
    change 2*(m+F.slots.k*b+S.slots.k*b)+2*extra≤
      12*DynamicLayout.mass r C+8*C+4*C*b+2*extra+2
    rw [show 4*C*b=4*(C*b) by ring]
    have massC : m≤DynamicLayout.mass r C := massOk
    omega
  · unfold PanelLease.finish
    change L+extra+extra=outBase G p h
    omega

/-- The same complete header stride encloses both packed slot tables.
Unused lane positions occupy physical cells; no scalar skip assumes
those words start at zero. -/
theorem layout_directory (X : Shape A n) (enc : K≃Fin q) (hb : 2^H≤b)
    (keys : ℕ→ℕ) (hist : Bool→ℕ) (time η : ℝ)
    (loc : let D := layout X enc hb g base keys hist time η
      PlaceAt (D.mobile base u) (D.start base u) (h+1) j p)
    (side : Bool) :
    let C := cols r n
    let D := layout X enc hb g base keys hist time η
    let G := D.mobile base u
    let d := D.start base u
    let T := G.twin (j+2^h)
    let B := if side then T.snd else T.fst
    let dst := T.addr+105+side.toNat*recOffset r C b+2*(C+b)
    T.addr+beginAt side+48≤d ∧
    B.table+2*(B.slots.k*B.slots.L)≤d ∧ dst+B.slots.k*(1+planes r)≤d := by
  intro C D G d T B dst
  let i := j+2^h
  let a := addr r C b base (D.stride*u) i
  let L := leftBase G p h
  let extra := PanelLease.extent (C+b) g
  let F := makePanel enc X false hb g L (a+105) (G.cut j) (G.cut i) (hist false) time η
  let S := makePanel enc X true hb g (L+extra) (a+105+recOffset r C b)
      (G.cut j) (G.cut i) (hist true) time η
  have same : T=⟨a,L+extra,F,S⟩ := layout_at X enc hb g base keys hist time η u h j p loc
  have timeRoom : i<Cuts.total r := by
    have upper := loc.between.1
    change j+2^(h+1)≤2^Cuts.height r at upper
    unfold i Cuts.total
    rw [Nat.pow_succ] at upper
    have H : 0<(2:ℕ)^h := Nat.two_pow_pos _
    omega
  have ad := header_in r C b base (D.stride*u) i timeRoom
  have atRoom : a+headerStride r C b+200≤d := by
    change _≤base+(D.stride*u)+DynamicLayout.count r C b+DynamicLayout.dist r
    exact ad.trans (Nat.le_add_right _ _)
  have rankC : r≤C := by unfold C WMI.PivotCache.Seed.cols;omega
  have fZone : span X false (G.cut j) (G.cut i)≤C :=
    (Nat.sub_le _ _).trans Band.first_le
  have sZone : span X true (G.cut j) (G.cut i)≤C :=
    ((Nat.sub_le _ _).trans Band.first_le).trans rankC
  have packets (i : Bool) (hi : span X i (G.cut j) (G.cut (j+2^h))≤C) :
      Rows.parts (span X i (G.cut j) (G.cut (j+2^h))) (2^H)*2^H≤C+b :=
    (ceil_mul_le _ _).trans (Nat.add_le_add hi hb)
  have fSlots : F.slots.k*F.slots.L≤C+b := packets false fZone
  have sSlots : S.slots.k*S.slots.L≤C+b := packets true sZone
  have Fk : F.slots.k≤C := (Rows.parts_le (Nat.two_pow_pos H)).trans fZone
  have Sk : S.slots.k≤C := (Rows.parts_le (Nat.two_pow_pos H)).trans sZone
  have Ft := Nat.mul_le_mul_right (1+planes r) Fk
  have St := Nat.mul_le_mul_right (1+planes r) Sk
  rw [Nat.add_comm 1] at Ft St
  have aF : F.table=a+105 := rfl
  have aS : S.table=a+105+recOffset r C b := rfl
  have total : headerStride r C b=105+2*recOffset r C b := rfl
  have rem : recOffset r C b=2*(C+b)+C*(planes r+1) := rfl
  change T.addr+beginAt side+48≤d ∧ (if side then T.snd else T.fst).table+
    2*((if side then T.snd else T.fst).slots.k*(if side then T.snd else T.fst).slots.L)≤d ∧
    T.addr+105+side.toNat*recOffset r C b+2*(C+b)+
      (if side then T.snd else T.fst).slots.k*(1+planes r)≤d
  rw [same]
  cases side
  · simp only [Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.zero_mul,Nat.add_zero,beginAt,
      Nat.add_comm 1]
    omega
  · simp only [ite_true,Bool.toNat_true,Nat.one_mul,beginAt,Nat.add_comm 1]
    omega

end
end WMI.Search.Build.BandTwin
