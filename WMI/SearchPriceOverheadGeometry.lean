import WMI.SearchPriceOverheadBase

/-! Bound all real preprocessing work at one level: row copy uses
the actual cap; the transposed block uses physical packet area; the
one charged ceiling per orientation is paid by the actual call count. -/
namespace WMI.Search.Build.CrossingBill
open WMI.Packed WMI.Packed.Tile WMI.Search
open Finset
noncomputable section
variable {m r n h H k L : ℕ} {side : Bool}
variable {rows cols : Fin m → ℕ}

structure Inventory (side : Bool) (r n h L : ℕ) (rows cols : Fin m → ℕ) : Prop where
  count : m≤4*r
  rowSum : (∑ i, rows i)≤ if side then n else r
  colSum : (∑ i, cols i)≤ if side then r else 3*n
  cutoff : ∀ i, rows i≤normal r n h side
  stripes : (∑ i, (Rows.parts (cols i) L:ℝ))≤
    (if side then (r:ℝ) else 3*(n:ℝ))/L+4*(r:ℝ)

private theorem cap_right (R : Geometry r n h L k) :
    (normal r n h true:ℝ)≤2*(n:ℝ)*h/r := by
  have rr : (0:ℝ)<r := by exact_mod_cast R.rank
  apply (le_div_iff₀ rr).mpr
  have A : normal r n h true*r≤2*n*h := by
    change (n*h+r-1)/r*r≤_
    have x := Nat.div_mul_le_self (n*h+r-1) r
    have p : r≤n*h := R.length.trans (Nat.le_mul_of_pos_right _ R.cut)
    rw [Nat.mul_assoc]
    omega
  exact_mod_cast A

theorem Geometry.base_ratios (R : Geometry r n h L k) :
    0≤norm r n h L ∧ (n:ℝ)/L≤norm r n h L ∧
      (n:ℝ)≤4*norm r n h L ∧ (r:ℝ)≤4*(n:ℝ)/L ∧
      (n:ℝ)/L≤4*norm r n h L/L ∧ (k:ℝ)*((n:ℝ)/L)≤2*norm r n h L ∧
      (n:ℝ)*h/L≤norm r n h L := by
  have lr : 0<(L:ℝ) := by exact_mod_cast R.lanes
  have pr : (1:ℝ)≤r := by exact_mod_cast Nat.one_le_of_lt R.rank
  have ph : (1:ℝ)≤Real.sqrt h := R.sqrtOne
  have rs : (1:ℝ)≤Real.sqrt r := Real.one_le_sqrt.mpr pr
  have nn : (0:ℝ)≤n := by positivity
  let X := norm r n h L
  have ex : X=((n:ℝ)/L)*Real.sqrt r*Real.sqrt h := by unfold X norm;ring
  have rL : (r:ℝ)≤4*(n:ℝ)/L := by simpa only [mul_div_assoc] using R.minor
  have w : ((n:ℝ)/L)*L≤4*X := by
    rw [ex]
    have x := mul_le_mul_of_nonneg_left R.laneBound (show 0≤(n:ℝ)/L by positivity)
    have p := le_mul_of_one_le_right (by positivity : 0≤((n:ℝ)/L)*Real.sqrt r) ph
    linarith only [x,p]
  have ge : ((n:ℝ)/L)≤X := by
    rw [ex]
    apply (le_mul_of_one_le_right (by positivity) rs).trans
    exact le_mul_of_one_le_right (by positivity) ph
  have hcut : Real.sqrt h≤Real.sqrt r := Real.sqrt_le_sqrt (by exact_mod_cast R.cutoff)
  have hm : (h:ℝ)≤Real.sqrt r*Real.sqrt h := by
    exact (Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) h)).symm.le.trans
      (mul_le_mul_of_nonneg_right hcut (Real.sqrt_nonneg _))
  refine ⟨by unfold norm;positivity,ge,?_,rL,(le_div_iff₀ lr).mpr w,?_,?_⟩
  · simpa [div_mul_cancel₀ _ lr.ne'] using w
  · change (k:ℝ)*((n:ℝ)/L)≤2*X
    rw [ex]
    have x := mul_le_mul_of_nonneg_right R.inner (show 0≤(n:ℝ)/L by positivity)
    have p := le_mul_of_one_le_right (by positivity : 0≤((n:ℝ)/L)*Real.sqrt r) ph
    linarith only [x,p]
  · change (n:ℝ)*h/L≤X
    rw [ex]
    have x := mul_le_mul_of_nonneg_left hm (show 0≤(n:ℝ)/L by positivity)
    convert x using 1 <;> ring

theorem Inventory.sums (G : Geometry r n h L k) (A : Inventory side r n h L rows cols) :
    (m:ℝ)≤16*norm r n h L ∧
    (∑ i, (rows i:ℝ))≤4*norm r n h L ∧
    (∑ i, (cols i:ℝ))≤12*norm r n h L ∧
    (∑ i, (Rows.parts (cols i) L:ℝ))≤19*(n:ℝ)/L ∧
    (∑ i, (rows i:ℝ)*cols i/L)≤3*norm r n h L ∧
    (∑ i, (rows i:ℝ)*Rows.parts (cols i) L)≤7*norm r n h L := by
  let X := norm r n h L
  obtain ⟨non,ge,nb,rr,nb',kt,nh⟩ := G.base_ratios
  have rn : (r:ℝ)≤n := by exact_mod_cast G.length
  have count : (m:ℝ)≤4*(r:ℝ) := by exact_mod_cast A.count
  have ar₀ : (∑ i, (rows i:ℝ))≤(if side then (n:ℝ) else r) := by
    cases side
    · exact_mod_cast A.rowSum
    · exact_mod_cast A.rowSum
  have yr₀ : (∑ i, (cols i:ℝ))≤(if side then (r:ℝ) else 3*n) := by
    cases side
    · exact_mod_cast A.colSum
    · exact_mod_cast A.colSum
  have ar : (∑ i, (rows i:ℝ))≤n := by
    cases side
    · exact ar₀.trans rn
    · exact ar₀
  have yr : (∑ i, (cols i:ℝ))≤3*n := by
    cases side
    · exact yr₀
    · simp only [ite_true] at yr₀
      linarith only [yr₀,rn,show (0:ℝ)≤n by positivity]
  have ws : (∑ i, (Rows.parts (cols i) L:ℝ))≤19*(n:ℝ)/L := by
    have hp := A.stripes
    rw [mul_div_assoc] at rr ⊢
    cases side
    · simp only [Bool.false_eq_true,ite_false,mul_div_assoc] at hp
      linarith only [hp,rr]
    · simp only [ite_true] at hp
      have v := div_le_div_of_nonneg_right rn (show 0≤(L:ℝ) by positivity)
      linarith only [hp,rr,v,show (0:ℝ)≤(n:ℝ)/L by positivity]
  have xy : (∑ i, (rows i:ℝ)*cols i/L)≤3*X := by
    cases side
    · have cap (i : Fin m) : (rows i:ℝ)≤h := by exact_mod_cast A.cutoff i
      calc
        _ ≤ ∑ i, (h:ℝ)*cols i/L :=
          sum_le_sum (fun i _ => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cap i) (by positivity)) (by positivity))
        _ = (h:ℝ)*(∑ i, (cols i:ℝ))/L := by rw [←sum_div,←mul_sum]
        _ ≤ (h:ℝ)*(3*n)/L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left yr (by positivity)) (by positivity)
        _ ≤ 3*X := by
          rw [show (h:ℝ)*(3*n)/L=3*((n:ℝ)*h/L) by ring]
          exact mul_le_mul_of_nonneg_left nh (by norm_num)
    · let S := (2*(n:ℝ)*h)/r
      have cs (i : Fin m) : (rows i:ℝ)≤S :=
        (Nat.cast_le.mpr (A.cutoff i)).trans (cap_right G)
      have Y : (∑ i, (cols i:ℝ))≤r := yr₀
      have rpos : (0:ℝ)<r := by exact_mod_cast G.rank
      have E : S*(r:ℝ)=2*n*h := div_mul_cancel₀ _ rpos.ne'
      calc
        _ ≤ ∑ i, S*cols i/L := sum_le_sum (fun i _ =>
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cs i) (by positivity)) (by positivity))
        _ = S*(∑ i, (cols i:ℝ))/L := by rw [←sum_div,←mul_sum]
        _ ≤ S*r/L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Y (by unfold S; positivity)) (by positivity)
        _ ≤ 3*X := by
          rw [E,show 2*(n:ℝ)*h/L=2*((n:ℝ)*h/L) by ring]
          exact (mul_le_mul_of_nonneg_left nh (by norm_num)).trans
            (mul_le_mul_of_nonneg_right (by norm_num) non)
  have aw : (∑ i, (rows i:ℝ)*Rows.parts (cols i) L)≤7*X := by
    calc
      _ ≤ ∑ i, ((rows i:ℝ)*cols i/L+rows i) :=
        sum_le_sum (fun i _ => by
          have p := mul_le_mul_of_nonneg_left (parts_upper (s:=cols i) G.lanes) (show (0:ℝ)≤rows i by positivity)
          rw [mul_add,←mul_div_assoc,mul_one] at p
          exact p)
      _ ≤ _ := by
        rw [sum_add_distrib]
        linarith only [xy,ar,nb]
  exact ⟨by linarith only [rn,count,nb],by linarith only [ar,nb],by linarith only [yr,nb],ws,xy,aw⟩

theorem Inventory.basic_sum (G : Geometry r n h L k) (A : Inventory side r n h L rows cols) :
    (∑ i, basic (rows i) (Rows.parts (cols i) L))≤50*norm r n h L := by
  obtain ⟨z,ge,_,_,_,_,_⟩ := G.base_ratios
  obtain ⟨countBound,a,y,w,xy,aw⟩ := A.sums G
  unfold basic
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [mul_div_assoc] at w
  linarith only [countBound,a,w,aw,ge,z]

theorem Inventory.left_sum (G : Geometry r n h L k) (A : Inventory false r n h L rows cols) :
    (∑ i, leftArea (rows i) k (Rows.parts (cols i) L))≤130*norm r n h L := by
  let X := norm r n h L
  obtain ⟨z,ge,_,rr,_,nk,_⟩ := G.base_ratios
  change (k:ℝ)*((n:ℝ)/L)≤2*X at nk
  obtain ⟨countBound,a,y,w,xy,aw⟩ := A.sums G
  have ar : (∑ i, (rows i:ℝ))≤r := by exact_mod_cast A.rowSum
  have cr : (m:ℝ)≤4*(r:ℝ) := by exact_mod_cast A.count
  have K₀ : ((∑ i, (rows i:ℝ))*k)≤8*X := by
    refine (mul_le_mul_of_nonneg_right (ar.trans rr) (by positivity : 0≤(k:ℝ))).trans ?_
    rw [show (4*(n:ℝ)/L)*(k:ℝ)=4*((k:ℝ)*((n:ℝ)/L)) by ring]
    linarith only [nk]
  have K₁ : (m:ℝ)*k≤32*X := by
    have z := mul_le_mul_of_nonneg_right (cr.trans (mul_le_mul_of_nonneg_left rr (by norm_num))) (show (0:ℝ)≤k by positivity)
    rw [show (4*(4*(n:ℝ)/L))*(k:ℝ)=16*((k:ℝ)*((n:ℝ)/L)) by ring] at z
    refine z.trans ?_
    linarith only [nk]
  have K₂ : (k:ℝ)*(∑ i, (Rows.parts (cols i) L:ℝ))≤38*X := by
    refine (mul_le_mul_of_nonneg_left w (by positivity : 0≤(k:ℝ))).trans ?_
    rw [show (k:ℝ)*(19*(n:ℝ)/L)=19*((k:ℝ)*((n:ℝ)/L)) by ring]
    linarith only [nk]
  unfold leftArea
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←sum_mul,←mul_sum]
  rw [mul_div_assoc] at w
  change _≤130*X
  linarith only [countBound,a,w,aw,ge,K₀,K₁,K₂,z]

theorem Inventory.right_sum (G : Geometry r n h (2^H) k) (A : Inventory true r n h (2^H) rows cols) :
    (∑ i, rightArea (rows i) k (cols i) H)≤200*(H+1)*norm r n h (2^H) := by
  let X := norm r n h (2^H)
  let L := (2:ℝ)^H
  obtain ⟨z,ge,nb,rr,_,nk,nh⟩ := G.base_ratios
  obtain ⟨countBound,a,y,w,xy,aw⟩ := A.sums G
  have ar : (∑ i, (rows i:ℝ))≤n := by exact_mod_cast A.rowSum
  have yr : (∑ i, (cols i:ℝ))≤r := by exact_mod_cast A.colSum
  have mc : (m:ℝ)≤4*(r:ℝ) := by exact_mod_cast A.count
  have Lpos : 0<L := by unfold L;positivity
  have mr : (r:ℝ)*L≤4*n := by
    apply (le_div_iff₀ Lpos).mp
    simpa [L,Nat.cast_pow,mul_div_assoc] using rr
  have ml : (m:ℝ)*L≤64*X := by
    have M := mul_le_mul_of_nonneg_right mc Lpos.le
    linarith only [M,mr,nb]
  have RR : (r:ℝ)≤4*(n:ℝ)/L := by simpa [L] using rr
  have NK : (k:ℝ)*((n:ℝ)/L)≤2*X := by simpa [L] using nk
  have mk : (m:ℝ)*k≤32*X := by
    have M := mul_le_mul_of_nonneg_right (mc.trans (mul_le_mul_of_nonneg_left RR (by norm_num))) (show (0:ℝ)≤k by positivity)
    rw [show (4*(4*(n:ℝ)/L))*(k:ℝ)=16*((k:ℝ)*((n:ℝ)/L)) by ring] at M
    linarith only [M,NK]
  have yak : (∑ i, (cols i:ℝ))*k≤8*X := by
    have M := mul_le_mul_of_nonneg_right (yr.trans RR) (show (0:ℝ)≤k by positivity)
    rw [show (4*(n:ℝ)/L)*(k:ℝ)=4*((k:ℝ)*((n:ℝ)/L)) by ring] at M
    linarith only [M,NK]
  have ak : (∑ i, (rows i:ℝ))*k/L≤2*X := by
    have M := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ar (show (0:ℝ)≤k by positivity)) Lpos.le
    rw [show (n:ℝ)*k/L=(k:ℝ)*((n:ℝ)/L) by ring] at M
    exact M.trans NK
  have yr' : (∑ i, (cols i:ℝ))≤4*X := by
    have rn : (r:ℝ)≤n := by exact_mod_cast G.length
    linarith only [yr,rn,nb]
  have xy' : (∑ i, (rows i:ℝ)*cols i/L)≤3*X := by simpa [L] using xy
  have E :
      (∑ i, rightArea (rows i) k (cols i) H)=
      ((∑ i, (rows i:ℝ)*cols i/L)+(∑ i, (rows i:ℝ))+(∑ i, (cols i:ℝ))+(m:ℝ)*L+
       ((∑ i,(rows i:ℝ))*k/L+(∑ i,(rows i:ℝ))+(m:ℝ)*k+(m:ℝ)*L))*((H:ℝ)+1)+
       (∑ i,(cols i:ℝ))*k := by
    unfold rightArea L
    simp only [←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_div]
  rw [E]
  have B : ((∑ i, (rows i:ℝ)*cols i/L)+(∑ i, (rows i:ℝ))+(∑ i, (cols i:ℝ))+(m:ℝ)*L+
       ((∑ i,(rows i:ℝ))*k/L+(∑ i,(rows i:ℝ))+(m:ℝ)*k+(m:ℝ)*L))≤180*X := by
    linarith only [xy',a,yr',ml,ak,mk,z]
  have T := mul_le_mul_of_nonneg_right B (by positivity : 0≤(H:ℝ)+1)
  have hp : X≤X*((H:ℝ)+1) := le_mul_of_one_le_right z (by
    exact le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) H))
  change _≤200*((H:ℝ)+1)*X
  linarith only [T,yak,hp,show 0≤X*((H:ℝ)+1) by unfold X norm;positivity]


end
end WMI.Search.Build.CrossingBill
