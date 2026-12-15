import WMI.SearchPanelLease

/-! Static native address checks for crossing invocations. The caller
provides only bounds on resident coordinates and indices: the actual
row list and arithmetic image may vary after every successful pivot. -/
namespace WMI.Search.Build.PanelLease
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Search.Gather WMI.Search.Gather.Numeric
open WMI.PivotCache

variable {b q N g line iota start L a k cols p v h e bank : ℕ}
variable {ids : ℕ → ℕ} {T : Site} {W : Warp} {M : Meta}

structure Ports (W : Warp) (M : Meta) (line N g iota : ℕ) : Prop where
  lineEq : M.line=line
  spill : M.spill=pos line N g 1
  lease : W.lease=pos line N g 4
  scratch : W.scratch=pos line N g 3
  dest : W.dst=pos line N g 2
  table : W.table=iota
  out : W.out=pos line N g 7

structure ForwardSource (W : Warp) (r k p q h : ℕ) : Prop where
  left : W.lp+r*W.ls+k*q≤h
  right : W.rp+k*W.rs+(p+2)*q≤h
  base : W.zp+r*W.rs+(p+2)*q≤h

theorem forward_ports (U : Site) (A : U=site line N g iota start L)
    (raw q r c before sources targets : ℕ) :
    Ports (U.fwd raw q r c L before) (metadata line N g sources targets) line N g iota := by
  subst U
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Sizes.mul (S : Sizes b q N g) {x y : ℕ} (hx : x≤N+1) (hy : y≤N+1) :
    x*(y*q)≤slab N g := by
  have D := S.block (k:=q) (i:=x) (j:=y) (by omega) (by omega) (by omega)
  convert D using 1
  ring

theorem Sizes.mul_double (S : Sizes b q N g) {x y x' y' : ℕ}
    (a : x≤N+1) (b : y≤N+1) (c : x'≤N+1) (d : y'≤N+1) :
    (x*y+x'*y')*q≤slab N g := by
  have C := S.block (k:=2*q) (i:=N+1) (j:=N+1) (by omega) (by omega) (by omega)
  have D := Nat.mul_le_mul_right q (Nat.add_le_add (Nat.mul_le_mul a b) (Nat.mul_le_mul c d))
  refine D.trans ?_
  convert C using 1
  ring

theorem forward_room (G : Ports W M line N g iota) (S : Sizes b q N g)
    (ha : a≤N) (hk : k≤N) (hp : p+1≤N) (live : p*L+v≤N)
    (lanes : L≤b) (lanePos : 0<L) (off : W.off<L) (tail : v≤L)
    (floor : h≤line) (iotaEnd : iota+max k (max a (p+1))≤h)
    (high : finish line N g<2^b) (idsSmall : ∀ i<a, ids i<cols)
    (src : ForwardSource W cols k p q h)
    (capacity : (a*k+k*(p+1))*q≤(N+2)^e) (lease : (N+2)^e≤slab N g) :
    Numeric.Room b q h (pos line N g 8) N e W M a k p L v ids ∧
    IndexCopy.RectRoom b q W.lp M.line W.table W.ls q W.lease a k ids id := by
  have H := pos_separate (line:=line) (g:=g) S.nonempty
  have small := S.small
  have right := src.right
  have base := src.base
  have left := src.left
  have am := S.mul (x:=a) (y:=k) (by omega) (by omega)
  have aw := S.mul (x:=a) (y:=p+1) (by omega) (by omega)
  have wa := S.mul (x:=p+1) (y:=a) (by omega) (by omega)
  have kw := S.mul (x:=k) (y:=p+1) (by omega) (by omega)
  have pq := S.mul (x:=1) (y:=p) (by omega) (by omega)
  simp only [Nat.one_mul] at pq
  have aMQ : a*k*q≤slab N g := by rwa [Nat.mul_assoc]
  have sumR : a*k*q+p*q+k*((p+1)*q)≤3*slab N g := by omega
  have sumB : p*q+a*((p+1)*q)≤2*slab N g := by omega
  have pr : p*L+v<2^b := by
    unfold pos at H
    omega
  have tab : W.table+max k (max a (p+1))≤h := G.table ▸ iotaEnd
  have baseLow : ∀ i<a, W.zp+ids i*W.rs+(p+2)*q≤h := by
    intro i hi
    have z := Nat.mul_le_mul_right W.rs (idsSmall i hi).le
    omega
  have rightLow : ∀ j<k, W.rp+j*W.rs+(p+2)*q≤h := by
    intro j hj
    have z := Nat.mul_le_mul_right W.rs hj.le
    omega
  have leftLow : ∀ i<a, ∀ j<k, W.lp+ids i*W.ls+(id j)*q+q≤h := by
    intro i hi j hj
    have I := Nat.mul_le_mul_right W.ls (idsSmall i hi).le
    have J := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at J
    simp only [id_eq]
    omega
  have outLow : ∀ i<p+1, ∀ j<a, W.dst+(id i)*q+(id j)*((p+1)*q)+q≤W.dst+a*((p+1)*q) := by
    intro i hi j hj
    have H₁ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hi)
    have H₂ := Nat.mul_le_mul_right ((p+1)*q) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at H₁ H₂
    simp only [id_eq]
    omega
  have EQ := G.lineEq
  have SP := G.spill
  have LE := G.lease
  have SC := G.scratch
  have DS := G.dest
  have OU := G.out
  have flagsFit : pos line N g 8<2^b := by unfold pos at H ⊢;omega
  unfold pos at H SP LE SC DS OU flagsFit ⊢
  refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,?_,lanes,off⟩,
    ⟨by omega,by omega,by omega,by omega,by omega,?_,lanes,off⟩,
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩,
    lanePos,lanes,tail,pr,by omega,tab,by omega,by omega,by omega,capacity,
    ?_,by omega,by omega,by omega,by omega,flagsFit⟩,
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩⟩
  · intro i hi
    simp only [id_eq]
    exact (rightLow i hi).trans (by omega)
  · exact fun i hi => (baseLow i hi).trans (by omega)
  · exact fun i x j y => (outLow i x j y).trans (by omega)
  · exact fun i hi => (rightLow i hi).trans (by omega)
  · exact fun i x j y => (leftLow i x j y).trans (by omega)

/-- The bank argument for a tiled matrix multiply. The arithmetic bound
is independent of the chronological source order. -/
theorem whole (ha : a≤N) (hk : k≤N) (hc : cols≤N)
    (ge : 3≤e) : Tile.WholeInput N e a k cols (a*k+k*cols) 0 (a*k) := by
  have base : N+2≤(N+2)^e := by
    simpa using (Nat.pow_le_pow_right (by omega : 0<N+2) (by omega : 1≤e))
  have s : a*k+k*cols≤(N+2)^e := by
    -- A square may have two operand rectangles. Choose degree at least
    -- three in general; the stronger bound below assumes this.
    have B := Nat.mul_le_mul ha hk
    have C := Nat.mul_le_mul hk hc
    have D : 2*(N*N)≤(N+2)^3 := by
      have h₁ := Nat.mul_le_mul (show N≤N+2 by omega) (show N≤N+2 by omega)
      rw [show 3=2+1 by decide,pow_succ,pow_two]
      exact (Nat.mul_le_mul (show 2≤N+2 by omega) h₁).trans_eq (Nat.mul_comm _ _)
    exact (show a*k+k*cols≤2*(N*N) by omega).trans
      (D.trans (Nat.pow_le_pow_right (by omega) ge))
  exact ⟨ha.trans (by omega),hk.trans (by omega),hc.trans (by omega),s,by omega,le_rfl⟩

end WMI.Search.Build.PanelLease
