import WMI.PivotRebase

/-!
# All singleton columns reset on one packed bank

The CPU computes the first packet and lane once, then advances by
a bounded carry. No list of indices, quotient table or initialized
workspace is required. Other low lanes of a shared packet are kept.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX.Bits
variable {F : Type} [Field F] {b q r n g h L d i j k p m ds a : ℕ}
  {s t v z : State b} {e : F ≃ Fin q}
  {H : Shape b q r n L a ds} {M : Matrix (Fin r) (Fin (cols r n)) F}

def Identity (M : Matrix (Fin r) (Fin (cols r n)) F) :=
  ∀ (i j : Fin r), M i ⟨n+r+j.val,by unfold Seed.cols;omega⟩ = if i.val=j.val then 1 else 0

structure Through (H : Shape b q r n L a ds) (e : F ≃ Fin q)
    (M : Matrix (Fin r) (Fin (cols r n)) F) (z s : State b) (i j : ℕ) : Prop where
  frame : Load.Outside z s a (r*ds)
  data : ∀ (x : Fin r) (y : Fin (cols r n)),
    y.val < n+r ∨ x.val < i ∨ (x.val=i ∧ y.val < n+r+j) →
      Stores e s a ds x.val y.val H.lanes H.limit (M x y)

omit [Field F] in
theorem Through.mem (P : Through H e M z s i j) (eq : t.mem = s.mem) :
    Through H e M z t i j := by
  refine ⟨fun x hx => (congrFun eq x).trans (P.frame _ hx),?_⟩
  intro x y h u
  unfold hit
  rw [eq];exact P.data x y h u

omit [Field F] in
theorem Through.row (P : Through H e M z s i r) : Through H e M z s (i+1) 0 := by
  refine ⟨P.frame,?_⟩
  intro x y h;apply P.data
  have := y.isLt
  unfold Seed.cols at this
  omega

theorem Through.put (P : Through H e M z s i j) (hi : i<r) (hj : j<r)
    (A : Identity M)
    (fr : Frame s t (site a ds q L i (n+r+j)) q)
    (pt : Index.Points s t (site a ds q L i (n+r+j)) q
      (channel b L (n+r+j) H.lanes H.limit) (2^(e (if i=j then 1 else 0)).val)) :
    Through H e M z t i (j+1) := by
  have h₁ : n+r+j < r+(n+r) := by omega
  have h₂ := (H.endRow h₁ i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right ds hi) a)
  have h₃ : a ≤ site a ds q L i (n+r+j) := by unfold site;omega
  refine ⟨fun x hx => (fr.mem x (by omega)).trans (P.frame _ hx),?_⟩
  intro x y h
  by_cases eq : x.val=i ∧ y.val=n+r+j
  · have xx : x = ⟨i,hi⟩ := Fin.ext eq.1
    have yy : y = ⟨n+r+j,h₁⟩ := Fin.ext eq.2
    have val : M x y = if i=j then 1 else 0 := by
      rw [xx,yy]; exact A ⟨i,hi⟩ ⟨j,hj⟩
    rw [val,eq.1,eq.2]
    exact written _ pt
  · exact other pt fr (P.data x y (by omega)) (H.fits x.isLt y.isLt)
      (H.separate h₁ y.isLt (by omega))

def cell (e : F ≃ Fin q) := Cmd.seq (put e) (block next)
def beginRow : List Op := [.mov 94 213,.mov 96 91,.mov 97 92,.lit 99 0]
def finishRow : List Op := [.alu .add 91 91 215,.alu .add 98 98 88,.alu .sub 93 93 88]
def sweep (e : F ≃ Fin q) := Cmd.loop 94 (cell e)
def line (e : F ≃ Fin q) := Cmd.seq (block beginRow) (.seq (sweep e) (block finishRow))
def scan (e : F ≃ Fin q) := Cmd.loop 93 (line e)
def perLine (q r : ℕ) := 10 + (18+14*q)*r

theorem sweep_run (U : Cursor s q r n L a ds i j) (P : Through H e M z s i j)
    (hi : i < r) (A : Identity M) (count : j+m=r) :
    ∃ t, Exec (sweep e) s (1+(18+14*q)*m) t ∧ Row t q r n L a ds i ∧
      Through H e M z t i r := by
  induction m generalizing s j with
  | zero =>
    have eq : j=r := by omega
    subst j
    have hz : s.reg 94 = word b 0 := by rw [U.todo,Nat.sub_self]
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨s,.stop hz,U.row,P⟩
  | succ m ih =>
    have hj : j<r := by omega
    have hx := H.count
    have ne : s.reg 94 ≠ word b 0 := by rw [U.todo];exact wNonzero (by omega) (by omega)
    obtain ⟨v,go,V,fr,pt⟩ := write H U hi hj e
    have D := P.put hi hj A fr pt
    obtain ⟨t,tail,post,Q⟩ := ih (advance H V hj) (D.mem rfl) (by omega)
    refine ⟨t,?_,post,Q⟩
    rw [show 1+(18+14*q)*(m+1)=1+(8+14*q+next.length)+1+(1+(18+14*q)*m) by
      rw [Nat.mul_succ];change 1+_ = 1+(8+14*q+8)+1+_;omega]
    exact .more ne (.seq go (block_exec _ _)) tail

theorem line_run (U : Row s q r n L a ds i) (P : Through H e M z s i 0)
    (hi : i < r) (A : Identity M) :
    ∃ t, Exec (line e) s (8+(18+14*q)*r) t ∧ Row t q r n L a ds (i+1) ∧
      Through H e M z t (i+1) 0 := by
  have beginAt : Cursor (execute beginRow s) q r n L a ds i 0 := by
    exact ⟨⟨U.one,U.symbols,U.init,U.index,U.rem,U.count,U.rank,U.stride,U.lanes⟩,
      U.rank,rfl,U.init,U.index⟩
  obtain ⟨t,he,Y,Z⟩ := sweep_run beginAt (P.mem rfl) hi A (Nat.zero_add r)
  have bound := H.count
  refine ⟨execute finishRow t,?_,⟨Y.one,Y.symbols,?_,Y.index,?_,?_,Y.rank,Y.stride,Y.lanes⟩,
    Z.row.mem rfl⟩
  · rw [show 8+(18+14*q)*r=beginRow.length+(1+(18+14*q)*r+finishRow.length) by
      simp [beginRow,finishRow];omega]
    exact .seq (block_exec _ _) (.seq he (block_exec _ _))
  · change Bin.eval .add (t.reg 91) (t.reg 215) = _
    rw [Y.init,Y.stride,wAdd]
    unfold site
    rw [Nat.succ_mul]
    congr 1;omega
  · change Bin.eval .sub (t.reg 93) (t.reg 88) = _
    rw [Y.rem,Y.one,wSub (by omega) (by omega),Nat.sub_sub]
  · change Bin.eval .add (t.reg 98) (t.reg 88) = _
    rw [Y.count,Y.one,wAdd]

theorem scan_run (U : Row s q r n L a ds i) (P : Through H e M z s i 0)
    (A : Identity M) (count : i+m=r) :
    ∃ t, Exec (scan e) s (1+perLine q r*m) t ∧ Through H e M z t r 0 := by
  induction m generalizing s i with
  | zero =>
    have eq : i=r := by omega
    subst i
    have hz : s.reg 93 = word b 0 := by rw [U.rem,Nat.sub_self]
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨s,.stop hz,P⟩
  | succ m ih =>
    have hi : i<r := by omega
    have hx := H.count
    have ne : s.reg 93 ≠ word b 0 := by rw [U.rem];exact wNonzero (by omega) (by omega)
    obtain ⟨v,go,V,D⟩ := line_run U P hi A
    obtain ⟨t,tail,Q⟩ := ih V D (by omega)
    refine ⟨t,?_,Q⟩
    rw [show 1+perLine q r*(m+1)=1+(8+(18+14*q)*r)+1+(1+perLine q r*m) by
      rw [Nat.mul_succ]; unfold perLine;omega]
    exact .more ne go tail


def setupRows (q : ℕ) : List Op :=
  [.lit 88 1,.lit 90 q,.alu .mul 91 239 90,.alu .add 91 212 91,
   .mov 92 240,.mov 93 213,.lit 98 0]

def code (e : F ≃ Fin q) :=
  Cmd.seq (.op (.alu .sub 93 251 213))
    (.seq Locate.code (.seq (block (setupRows q)) (scan e)))

def ticks (q r n L : ℕ) := 15+5*((n+r)/L)+perLine q r*r

structure Args (s : State b) (r n L a ds : ℕ) : Prop where
  base : s.reg 212 = word b a
  rank : s.reg 213 = word b r
  stride : s.reg 215 = word b ds
  cols : s.reg 251 = word b (Seed.cols r n)
  lanes : s.reg 252 = word b L

theorem exec (A : Args s r n L a ds) (P : Through H e M s s 0 0) (I : Identity M) :
    ∃ t, Exec (code e) s (ticks q r n L) t ∧ Through H e M s t r 0 := by
  let u := (Op.alu .sub 93 251 213).exec s
  have ht := H.count
  have id : u.reg 93 = word b (n+r) := by
    change Bin.eval .sub (s.reg 251) (s.reg 213) = _
    rw [A.cols,A.rank,Seed.cols,wSub ht (by omega),Nat.add_sub_cancel_left]
  obtain ⟨v,go,V,W,mem⟩ := Locate.locate_exec id (show u.reg 252=word b L from A.lanes)
    H.lanes (H.limit.trans_lt Nat.lt_two_pow_self) (by omega)
  have va : v.reg 212 = word b a := (Rows.saved go 212 (Locate.saves _ (by decide))).trans A.base
  have vr : v.reg 213 = word b r := (Rows.saved go 213 (Locate.saves _ (by decide))).trans A.rank
  have vs : v.reg 215 = word b ds := (Rows.saved go 215 (Locate.saves _ (by decide))).trans A.stride
  have vl : v.reg 252 = word b L := (Rows.saved go 252 (Locate.saves _ (by decide))).trans A.lanes
  have row : Row (execute (setupRows q) v) q r n L a ds 0 := by
    refine ⟨rfl,rfl,?_,W,vr,rfl,vr,vs,vl⟩
    change Bin.eval .add (v.reg 212) (Bin.eval .mul (v.reg 239) (word b q)) = _
    rw [va,V,wMul,wAdd,site,Nat.zero_mul,Nat.add_zero]
  obtain ⟨t,run,done⟩ := scan_run row (P.mem mem) I (Nat.zero_add r)
  refine ⟨t,?_,done⟩
  rw [show ticks q r n L=1+(6+5*((n+r)/L)+((setupRows q).length+(1+perLine q r*r))) by
    simp [ticks,setupRows];omega]
  exact .seq .op (.seq go (.seq (block_exec _ _) run))

theorem small (q : ℕ) (hr : 0<r) (hn : r≤n) (L : ℕ) :
    ticks q r n L ≤ (53+14*q)*(r*n) := by
  have hx := Nat.div_le_self (n+r) L
  have a := Nat.le_mul_of_pos_left n hr
  have u := Nat.mul_le_mul_left ((18+14*q)*r) hn
  have v := Nat.mul_le_mul_left r hn
  unfold ticks perLine
  nlinarith only [a,u,v,hx,hr,hn]

end WMI.PivotCache.Rebase
