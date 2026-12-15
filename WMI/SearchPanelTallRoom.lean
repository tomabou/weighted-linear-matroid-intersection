import WMI.SearchPanelNumericRoom

/-! The right cut computes in the dual orientation. These are the actual
three transpose intervals, source covers and packed operand/result bounds
of that machine program. Nothing here assumes a product value. -/
namespace WMI.Search.Build.PanelLease
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Search.Gather WMI.Search.Gather.Numeric
open WMI.PivotCache WMI.StepTranspose
variable {b q N g line iota start H a k limit p v h e bank : ℕ}
variable {ids : ℕ → ℕ} {W : Warp} {M : Meta}

theorem ceil_mul_le (x L : ℕ) : Rows.parts x L*L≤x+L := by
  unfold Rows.parts
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem size_trans (S : Sizes b q N g) {x y : ℕ} (hx : x≤N) (hy : y≤N) (lane : 2^H≤b) :
    q+2^H+(Rect.endOf 0 q (2^H) (Rows.parts x (2^H)) (Rows.parts y (2^H))+q)≤slab N g := by
  let L := 2^H
  let P := N+2
  have hl : L≤N := lane.trans S.width
  have X : Rows.parts x L*L+1≤2*P := by
    have C := ceil_mul_le x L
    unfold P
    omega
  have Y : Rows.parts y L≤P := by
    exact (Rows.parts_le (Nat.two_pow_pos _)).trans (by unfold P;omega)
  have D := Nat.mul_le_mul X (Nat.mul_le_mul_right q Y)
  have E : 2*P*(P*q)=2*q*P*P := by ring
  rw [E] at D
  have h₁ : q≤(q+1)*P*P := by
    refine (Nat.le_succ _).trans ?_
    exact (Nat.le_mul_of_pos_right _ (by unfold P;omega)).trans
      (Nat.le_mul_of_pos_right _ (by unfold P;omega))
  have h₂ : L≤(q+1)*P*P := by
    refine (show L≤P by unfold P;omega).trans ?_
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by unfold P;omega))
  have fit := S.block (k:=6*(q+1)) (i:=P) (j:=P) (by omega) le_rfl le_rfl
  rw [show 6*(q+1)*P*P=2*q*P*P+3*((q+1)*P*P)+q*P*P+3*P*P by ring] at fit
  unfold Rect.endOf
  change q+L+(0+ (Rows.parts x L*L+1)*(Rows.parts y L*q)+q)≤_
  omega

theorem first_tail (S : Sizes b q N g) {x y : ℕ} (hx : x≤N) (hy : y≤N) (lane : 2^H≤b) :
    q+2^H+x*Rows.stride y q (2^H)≤slab N g := by
  let L := 2^H
  let P := N+2
  have hL : L≤N := lane.trans S.width
  have hs : y≤P := by unfold P;omega
  have hR := (Rows.parts_le (n:=y) (Nat.two_pow_pos H)).trans hs
  have wh : x*Rows.stride y q L≤q*P*P := by
    have I := Nat.mul_le_mul (show x≤P by unfold P;omega) (Nat.mul_le_mul_right q hR)
    have eq : P*(P*q)=q*P*P := by ring
    rw [eq] at I
    exact I
  have hq : q≤(q+1)*P*P := by
    refine (Nat.le_succ _).trans ?_
    exact (Nat.le_mul_of_pos_right _ (by unfold P;omega)).trans
      (Nat.le_mul_of_pos_right _ (by unfold P;omega))
  have hl : L≤(q+1)*P*P := by
    refine (show L≤P by unfold P;omega).trans ?_
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by unfold P;omega))
  have fit := S.block (k:=3*(q+1)) (i:=P) (j:=P) (by omega) le_rfl le_rfl
  rw [show 3*(q+1)*P*P=q*P*P+2*((q+1)*P*P)+P*P by ring] at fit
  change q+L+x*Rows.stride y q L≤_
  omega

structure TallSource (W : Warp) (m a k p q h H : ℕ) : Prop where
  left : W.lp+a*W.ls+k*q≤h
  right : W.rp+m*W.vp+Rows.parts k (2^H)*q≤h
  base : W.zp+m*W.rs+(p+2)*q≤h
  height : W.vs=H

theorem tall_ports (U : Site) (A : U=site line N g iota start (2^H))
    (ub bb vt r before sources targets : ℕ) :
    Ports (Tall.Fixed.site U ub bb vt q r H before) (metadata line N g sources targets) line N g iota := by
  subst U
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- One complete nonempty right-cut numeric lease. The empty branch does
not call this routine and needs no workspace preparation. -/
theorem tall_room (G : Ports W M line N g iota) (radix : W.radix=pos line N g 5)
    (S : Sizes b q N g) (B : Sizes b q N e) (lease : (N+2)^e≤slab N g)
    {y : ℕ} (ha : a≤N) (hk : k≤N) (hy : y≤N) (hpos : 0<a)
    (len : y=p*2^H+v) (valid : 0<v) (tail : v≤2^H)
    (lanes : 2^H≤b) (off : W.off<2^H)
    (floor : h≤line) (iotaEnd : iota+max (max y k) (max a (p+1))≤h)
    (high : finish line N g<2^b) (idsSmall : ∀ i<a, ids i<limit)
    (src : TallSource W limit y k p q h H) :
    Tall.Bounds b q H ((N+2)^e) (pos line N g 8) a k y p v M W ids := by
  let L := 2^H
  have LP : 0<L := Nat.two_pow_pos H
  have ht : L≤N := lanes.trans S.width
  have w : p+1≤N := by
    rw [←Tall.parts len valid tail]
    exact (Rows.parts_le LP).trans hy
  have kz' : Rows.parts k L≤k := Rows.parts_le LP
  have az' : Rows.parts a L≤a := Rows.parts_le LP
  have kz : Rows.parts k L≤N := kz'.trans hk
  have az : Rows.parts a L≤N := az'.trans ha
  have s₀ := size_trans (H:=H) S ha hk lanes
  have s₁ := size_trans (H:=H) S hk ha lanes
  have s₂ := size_trans (H:=H) S hy ha lanes
  have s₃ := size_trans (H:=H) S ha hy lanes
  have f₀ : q+L+a*Rows.stride k q L≤slab N g := first_tail (H:=H) S ha hk lanes
  have f₁ := first_tail (H:=H) S hy ha lanes
  have aw := S.mul (x:=a) (y:=p+1) (by omega) (by omega)
  have wa := S.mul (x:=p+1) (y:=a) (by omega) (by omega)
  have pu := S.mul (x:=1) (y:=p) (by omega) (by omega)
  simp only [Nat.one_mul] at pu
  have YK := S.mul (x:=y) (y:=k) (by omega) (by omega)
  have YK' : y*k*q≤slab N g := by rwa [Nat.mul_assoc]
  have fitMul : y*k*q+Planes.endDst 0 q H a k≤(N+2)^e := by
    -- Move the physical operand footprint and one transpose endpoint
    -- into the same consumer bank. Both are charged to its polynomial
    -- upper bound, not to separate fictitious scratch.
    have body := B.body
    let P := N+2
    have X : Rows.parts k L*L+1≤2*P := by
      have := ceil_mul_le k L
      unfold P
      omega
    have Y : Rows.parts a L≤P := az.trans (by unfold P;omega)
    have D := Nat.mul_le_mul X (Nat.mul_le_mul_right q Y)
    have E : 2*P*(P*q)=2*q*P*P := by ring
    rw [E] at D
    have KK := Nat.mul_le_mul (show y≤P by unfold P;omega) (show k≤P by unfold P;omega)
    have JJ := Nat.mul_le_mul_right q KK
    rw [show P*P*q=q*P*P by ring] at JJ
    have hq : q≤(q+1)*P*P := by
      refine (Nat.le_succ _).trans ?_
      exact (Nat.le_mul_of_pos_right _ (by unfold P;omega)).trans
        (Nat.le_mul_of_pos_right _ (by unfold P;omega))
    have fit := B.block (k:=4*(q+1)) (i:=P) (j:=P) (by omega) le_rfl le_rfl
    rw [show 4*(q+1)*P*P=3*q*P*P+((q+1)*P*P)+3*P*P by ring] at fit
    change y*k*q+((0+(Rows.parts k L*L+1)*(Rows.parts a L*q))+q)≤_
    have cross : (Rows.parts k L*L+1)*(Rows.parts a L*q)≤2*q*P*P := E ▸
      (Nat.mul_le_mul X (Nat.mul_le_mul_right q Y))
    have link : 2*q*P*P+q*P*P=3*q*P*P := by ring
    exact (show y*k*q+((0+(Rows.parts k L*L+1)*(Rows.parts a L*q))+q)≤
      3*q*P*P+((q+1)*P*P)+3*P*P by omega).trans fit
  have sA : ∀ j, Planes.endSrc j q H a k=j+Planes.endSrc 0 q H a k := by intro j;simp only [Planes.endSrc,Rect.endOf,Nat.zero_add,Nat.add_assoc]
  have sB : ∀ j, Planes.endDst j q H a k=j+Planes.endDst 0 q H a k := by intro j;simp only [Planes.endDst,Rect.endOf,Nat.zero_add,Nat.add_assoc]
  have sC : ∀ j, Planes.endSrc j q H y a=j+Planes.endSrc 0 q H y a := by intro j;simp only [Planes.endSrc,Rect.endOf,Nat.zero_add,Nat.add_assoc]
  have sD : ∀ j, Planes.endDst j q H y a=j+Planes.endDst 0 q H y a := by intro j;simp only [Planes.endDst,Rect.endOf,Nat.zero_add,Nat.add_assoc]
  have sA0 : q+L+Planes.endSrc 0 q H a k≤slab N g := s₀
  have sB0 : q+L+Planes.endDst 0 q H a k≤slab N g := s₁
  have sC0 : q+L+Planes.endSrc 0 q H y a≤slab N g := s₂
  have sD0 : q+L+Planes.endDst 0 q H y a≤slab N g := s₃
  have D := pos_separate (line:=line) (g:=g) S.nonempty
  have small := S.small
  have EQ := G.lineEq
  have SP := G.spill
  have LE := G.lease
  have SC := G.scratch
  have DS := G.dest
  have OU := G.out
  have TA := G.table
  have flagsFit : pos line N g 8<2^b := by unfold pos at D ⊢;omega
  unfold pos at D SP LE SC DS OU radix flagsFit ⊢
  have corr : W.radix+(W.radix-W.lease)=line+6*slab N g := by omega
  have shift : W.scratch+q+L≤W.lease := by omega
  have work : W.scratch+q+L≤2^b := by omega
  have readLeft := src.left
  have readRight : W.rp+limit*W.vp+Rows.parts k L*q≤h := src.right
  have readBase := src.base
  have Lsrc : ∀ i<y, ∀ j<k, W.lp+(id i)*W.ls+(id j)*q+q≤W.lease := by
    intro i hi j hj
    have X := Nat.mul_le_mul_right W.ls hi.le
    have Y := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at Y
    simp only [id_eq]
    omega
  have Rsrc : ∀ i<a, ∀ j<Rows.parts k L, W.rp+(ids i)*W.vp+(id j)*q+q≤W.scratch+q+L := by
    intro i hi j hj
    have X := Nat.mul_le_mul_right W.vp ((idsSmall i hi).le)
    have Y := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at Y
    simp only [id_eq]
    omega
  have Bsrc : ∀ i<a, W.zp+(ids i)*W.rs+(p+2)*q≤W.dst := by
    intro i hi
    have X := Nat.mul_le_mul_right W.rs ((idsSmall i hi).le)
    omega
  have outLow : ∀ i<p+1, ∀ j<a, W.dst+(id i)*q+(id j)*((p+1)*q)+q≤W.dst+a*((p+1)*q) := by
    intro i hi j hj
    have X := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hi)
    have Y := Nat.mul_le_mul_right ((p+1)*q) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at X Y
    simp only [id_eq]
    omega
  have FP : Planes.Room b q (W.scratch+q+L) (W.lease+y*k*q) (W.scratch+q) H a k := by
    refine ⟨S.field,lanes,?_,?_,work,by omega,by omega,.inl ?_,.inr le_rfl,.inr ?_⟩
    all_goals try rw [sA]
    all_goals try rw [sB]
    all_goals omega
  have RP : Planes.Room b q W.radix (W.radix+(W.radix-W.lease)) (W.scratch+q) H y a := by
    refine ⟨S.field,lanes,?_,?_,work,by omega,by omega,.inl ?_,.inr ?_,.inr ?_⟩
    all_goals try rw [sC]
    all_goals try rw [sD,corr]
    all_goals omega
  have Comp : Tall.Room (Tall.lift W M q H) b q H a k y ((N+2)^e) ids := by
    have ip : W.table+max (max y k) (Rows.parts a L)≤W.scratch+q := by omega
    have fi : q+L+a*(Rows.parts k L*q)≤slab N g := f₀
    have H0 : W.lease+y*(k*q)≤2^b := by rw [←Nat.mul_assoc];omega
    have H1 : W.scratch+q+L+a*(Rows.parts k L*q)≤2^b := by omega
    refine ⟨⟨by omega,by omega,by omega,H0,by simpa only [Tall.lift] using (show W.table+y≤W.lease by omega),
      by simpa only [Tall.lift] using (show W.table+k≤W.lease by omega),Lsrc⟩,
      ⟨by omega,by omega,by exact (Rows.parts_le (n:=k) (Nat.two_pow_pos H)).trans_lt (by omega),H1,by simpa only [Tall.lift] using (show M.line+a≤W.scratch+q+L by omega),
      by simp only [Tall.lift]; change W.table+Rows.parts k L≤W.scratch+q+L; omega,Rsrc⟩,FP,RP,
      by simpa only [Tall.lift] using (show M.line+a≤W.scratch+q+L by omega),
      by simpa only [Tall.lift] using (show W.table+max (max y k) (Rows.parts a L)≤W.scratch+q+L by omega),
      ip,?_,shift,?_,by simpa only [Tall.lift] using (show W.lease+(N+2)^e≤W.radix by omega),
      by simpa only [Tall.lift] using (show W.lease<2^b by omega),hpos,by omega⟩
    · change W.scratch+q+L+a*Rows.stride k q L≤W.lease
      omega
    · change Planes.endDst (W.lease+y*k*q) q H a k≤_
      change Planes.endDst (W.lease+y*k*q) q H a k≤W.lease+(N+2)^e
      rw [sB]
      omega
  have patch : Tall.Patch b q (line+8*slab N g) a (p+1) M W := by
    refine ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega,flagsFit⟩
    exact fun i hi j hj => (outLow i hi j hj).trans (by omega)
  refine ⟨Comp,patch,⟨by omega,by omega,by omega,by omega,by omega,Bsrc,lanes,off⟩,
    src.height,len,valid,tail,by omega,?_,?_⟩
  · rw [sD,corr]
    omega
  · have f1 : q+L+y*Rows.stride a q L≤slab N g := f₁
    have I : y*Rows.stride a q L≤slab N g := by omega
    change W.radix+y*Rows.stride a q L≤_
    omega

end WMI.Search.Build.PanelLease
