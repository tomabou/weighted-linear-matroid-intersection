import WMI.PivotTwinDualPrepare
import WMI.GXRack

/-! A fixed simultaneous placement of both native numerical planes.
The primal lease addresses are the existing Bank.ptr powers. Reverse
scratch and both transpose destinations fit BEFORE the existing counter
and journal, even at the worst active packet padding. The low key,
header, and permanent-to-position tables also have concrete addresses. -/
namespace WMI.PivotCache.TwinDual.PlaceFixed
open WMI.RAM WMI.Contract WMI.Packed WMI.StepTranspose WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side)
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {e : F ≃ Fin q} {η : ℝ}

def edge (P : Engines e η g h) := P.reserve-1
def X (P : Engines e η g h) (n : ℕ) := Bank.ptr (edge P) n

def lowKeys (n : ℕ) := Bank.ptr 8 n
def lowMap (r n : ℕ) (x : Bool) := lowKeys n+4+(if x then cols r n+25 else 0)
def lowHeader (r n : ℕ) (x : Bool) := lowMap r n x+cols r n
def reverseScan (u : ℕ) (x : Bool) := if x then 2*u else u

def site (P : Engines e η g h) (r n H : ℕ)
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) (x : Bool) : Site r n :=
  let scan := reverseScan (X P n) x
  let u := scan+r
  let base := u+(r+1)*Rows.stride r q (2^H)
  ⟨perm x,lowMap r n x,lowHeader r n x,scan,u,base,Planes.endDst base q H r (cols r n)⟩

def layout (P : Engines e η g h) (r n H : ℕ)
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) : Layout r n :=
  ⟨site P r n H perm,lowKeys n⟩

theorem key_slot (P : Engines e η g h) (perm : Bool→Fin (cols r n) ≃ Fin (cols r n)) :
    (layout P r n H perm).keys=Bank.ptr 8 n := rfl

private theorem edge_eq (P : Engines e η g h) :
    edge P = h+Twin.grid q h+P.lease true := by
  unfold edge Engines.reserve Bank.next Twin.grid
  omega

theorem cell_eq (P : Engines e η g h) :
    P.cell n=(n+2)*X P n := by
  unfold Engines.cell X Bank.ptr
  rw [show P.reserve=edge P+1 by unfold edge Engines.reserve Bank.next;omega,pow_succ, Nat.mul_comm]

private theorem primal_bound (_P : Engines e η g h) (S : Twin.Space q r n g h) (x : Bool) :
    bankTop q r n H g h x ≤ (n+2)^(Twin.grid q (side g h x)) := by
  unfold bankTop Twin.grid
  exact Mirror.extent (by unfold cols;omega)
    (Bank.cols_le S.pos S.rank (show 8≤side g h x+3 from (S.exp x).trans (Nat.le_add_right _ _)))
    (Bank.arena (S.pos.trans_le S.rank) _) (Nat.two_pow_pos H)

private theorem below_right (P : Engines e η g h) (S : Twin.Space q r n g h) :
    bankEnd P r n H false≤start g h n true := by
  have hb := primal_bound (H:=H) P S false
  change bankTop q r n H g h false≤(n+2)^(Twin.grid q g) at hb
  let d := Twin.grid q g
  change bankTop q r n H g h false≤(n+2)^d at hb
  let v := g+d+P.lease false
  have endEq : (n+2)^(v+1)=start g h n true := by
    change (n+2)^(v+1)=(n+2)^h
    congr 1
    exact P.next.symm
  have hA : 2≤n+2 := by omega
  have ht := Nat.pow_le_pow_right (show 0<n+2 by omega) (show d≤v by dsimp [v];omega)
  have hf := Nat.pow_le_pow_right (show 0<n+2 by omega) (show P.lease false≤v by dsimp [v];omega)
  have cut := Nat.mul_le_mul_left ((n+2)^v) hA
  rw [←endEq,pow_succ]
  unfold bankEnd
  omega

private theorem below_reverse (P : Engines e η g h) (S : Twin.Space q r n g h) :
    bankEnd P r n H true≤X P n := by
  have hb := primal_bound (H:=H) P S true
  change bankTop q r n H g h true≤(n+2)^(Twin.grid q h) at hb
  have hT : Twin.grid q h+1≤edge P := by rw [edge_eq];have := S.right;omega
  have hL : P.lease true+1≤edge P := by rw [edge_eq];have := S.right;omega
  have hp := Nat.pow_le_pow_right (show 0<n+2 by omega) hT
  have hl := Nat.pow_le_pow_right (show 0<n+2 by omega) hL
  rw [pow_succ] at hp hl
  have AA : 2≤n+2 := by omega
  have yp := Nat.mul_le_mul_left ((n+2)^(Twin.grid q h)) AA
  have yl := Nat.mul_le_mul_left ((n+2)^(P.lease true)) AA
  change bankTop q r n H g h true+(n+2)^(P.lease true)≤(n+2)^(edge P)
  omega

private theorem powRoom (A q : ℕ) (ha : 3≤A) :
    (10+12*q)*(A*A)≤A^(q+7) := by
  have hq : q+1≤2^q := Nat.lt_two_pow_self
  have hval : 10+12*q≤A^(q+5) := by
    calc
      _ ≤ 32*(q+1) := by omega
      _ ≤ 2^5*2^q := Nat.mul_le_mul_left 32 hq
      _ = 2^(q+5) := by rw [←pow_add,Nat.add_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have H := Nat.mul_le_mul_right (A*A) hval
  rw [←pow_two,←pow_add] at H
  simpa only [pow_two] using H

private theorem padded (x L : ℕ) : Rows.parts x L*L≤x+L :=
  (Nat.div_mul_le_self _ _).trans (Nat.sub_le (x+L) 1)

private theorem extraSource {L : ℕ} (hr : r≤n) (hl : L≤n+2) (hp : 0<L) :
    (Rows.parts r L*L+1)*(Rows.parts (cols r n) L*q)+q≤(10+12*q)*((n+2)*(n+2)) := by
  let A := n+2
  have hA : 1≤A := by unfold A;omega
  have hA' : A≤A*A := by simpa using Nat.mul_le_mul_left A hA
  have ha : Rows.parts r L*L+1≤3*A := by
    have := padded r L
    unfold A;omega
  have hn : cols r n≤3*A := by unfold cols A;omega
  have hb := Nat.mul_le_mul_right q ((Rows.parts_le hp).trans hn)
  have hh := Nat.mul_le_mul ha hb
  rw [show 3*A*(3*A*q)=9*(q*(A*A)) by ring] at hh
  have hq := Nat.mul_le_mul_left q (show 1≤A*A by omega)
  rw [show (10+12*q)*(A*A)=10*(A*A)+12*(q*(A*A)) by ring]
  omega

private theorem src_before (P : Engines e η g h) (S : Twin.Space q r n g h)
    (hl : 2^H≤n+2) (x : Bool) :
    Planes.endSrc (ReverseRefresh.src (side g h x) n q r (cols r n)) q H r (cols r n)≤X P n := by
  have hw := primal_bound (H:=H) P S x
  have hstart : ReverseRefresh.src (side g h x) n q r (cols r n) ≤ bankTop q r n H g h x := by
    unfold ReverseRefresh.src bankTop Bank.top Start.offset Start.scratch
    omega
  have hE := extraSource (q:=q) (r:=r) (n:=n) S.rank hl (Nat.two_pow_pos H)
  have hva := hE.trans (powRoom (n+2) q (by have := S.pos;have := S.rank;omega))
  have hg : g≤h := by
    have hp := P.next
    unfold Bank.next at hp
    omega
  have grid : Twin.grid q (side g h x)≤Twin.grid q h := by
    cases x
    · change Twin.grid q g≤Twin.grid q h
      unfold Twin.grid Mirror.degree Start.degree
      omega
    · exact le_rfl
  have hh : Twin.grid q (side g h x)+1≤edge P := by rw [edge_eq];have := S.right;omega
  have hq : q+7+1≤edge P := by
    rw [edge_eq]
    have h8 := S.right
    unfold Twin.grid Mirror.degree Start.degree
    omega
  have dp := Nat.pow_le_pow_right (show 0<n+2 by omega) hh
  have qp := Nat.pow_le_pow_right (show 0<n+2 by omega) hq
  rw [pow_succ] at dp qp
  have d2 := Nat.mul_le_mul_left ((n+2)^(Twin.grid q (side g h x))) (show 2≤n+2 by omega)
  have q2 := Nat.mul_le_mul_left ((n+2)^(q+7)) (show 2≤n+2 by omega)
  change ReverseRefresh.src (side g h x) n q r (cols r n)+
    (Rows.parts r (2^H)*2^H+1)*(Rows.parts (cols r n) (2^H)*q)+q≤(n+2)^(edge P)
  omega

private theorem revSize (P : Engines e η g h) (S : Twin.Space q r n g h)
    (hl : 2^H≤n+2) (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) (x : Bool) :
    endReverse (site P r n H perm x) q H =
      (site P r n H perm x).tile+2^H ∧
    endReverse (site P r n H perm x) q H+4≤reverseScan (X P n) x+X P n ∧
    endReverse (site P r n H perm x) q H≤reverseScan (X P n) x+(n+2)^(q+7) := by
  let A := n+2
  let L := 2^H
  let U := site P r n H perm x
  have hr := S.rank
  have hp : 0<L := Nat.two_pow_pos _
  have oneA : 1≤A := by unfold A;omega
  have a2 : A≤A*A := by simpa using Nat.mul_le_mul_left A oneA
  have ha : Rows.parts (cols r n) L*L+1≤5*A := by
    have := padded (cols r n) L
    change L≤A at hl
    unfold cols A at *
    omega
  have hb : Rows.stride r q L≤A*q :=
    Nat.mul_le_mul_right q ((Rows.parts_le hp).trans (by unfold A;omega))
  have hb1 := Nat.mul_le_mul (show r+1≤2*A by unfold A;omega) hb
  have hc1 := Nat.mul_le_mul ha hb
  rw [show 2*A*(A*q)=2*(q*(A*A)) by ring] at hb1
  rw [show 5*A*(A*q)=5*(q*(A*A)) by ring] at hc1
  have z : r+(r+1)*Rows.stride r q L+
      (Rows.parts (cols r n) L*L+1)*Rows.stride r q L+q+L≤(10+12*q)*(A*A) := by
    change L≤A at hl
    have q1 := Nat.mul_le_mul_left q (show 1≤A*A by omega)
    rw [show (10+12*q)*(A*A)=10*(A*A)+12*(q*(A*A)) by ring]
    dsimp [A] at a2
    change A≤A*A at a2
    omega
  have hq : q+8≤edge P := by
    rw [edge_eq]
    have h8 := S.right
    unfold Twin.grid Mirror.degree Start.degree
    omega
  have hA : 3≤A := by unfold A;have := S.pos;omega
  have hpow : A≤A^(q+7) := by
    simpa using Nat.pow_le_pow_right (n:=A) (by omega) (show 1≤q+7 by omega)
  have hpB := z.trans (powRoom A q hA)
  have hC := Nat.pow_le_pow_right (show 0<A by omega) hq
  rw [show q+8=q+7+1 by omega,pow_succ] at hC
  have h3 := Nat.mul_le_mul_left (A^(q+7)) hA
  have powFit := hC
  have H₀ : U.tile=Planes.endDst U.base q H r (cols r n) := rfl
  have H₁ : U.scan+r≤U.tile := by
    change U.scan+r≤(U.scan+r+(r+1)*Rows.stride r q L)+_+q
    omega
  have H₂ : U.u+(r+1)*Rows.stride r q L≤U.tile := by
    change U.base≤U.tile
    rw [H₀]
    unfold Planes.endDst Rect.endOf
    omega
  have endex : endReverse U q H=U.tile+L := by
    unfold endReverse
    have h₀ : U.scan+r≤U.tile+L := by omega
    have h₁ : U.u+(r+1)*Rows.stride r q L≤U.tile+L := by omega
    have h₂ : Planes.endDst U.base q H r (cols r n)≤U.tile+L := by omega
    rw [show (2^H : ℕ)=L from rfl,max_eq_right h₂,max_eq_right h₁,max_eq_right h₀]
  have hs : U.tile+L =
      reverseScan (X P n) x+r+(r+1)*Rows.stride r q L+
        (Rows.parts (cols r n) L*L+1)*Rows.stride r q L+q+L := rfl
  refine ⟨endex,?_,?_⟩
  · rw [endex,hs]
    change _≤X P n at powFit
    omega
  · rw [endex,hs]
    change _≤reverseScan (X P n) x+A^(q+7)
    omega

theorem stops_before_spill (P : Engines e η g h) (S : Twin.Space q r n g h)
    (hl : 2^H≤n+2) (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) :
    stop (layout P r n H perm) q H+4≤P.cell n := by
  have h := (revSize P S hl perm true).2.1
  simp only [reverseScan,ite_true] at h
  have h3 : 3≤n+2 := by have := S.pos;have := S.rank;omega
  have hc := Nat.mul_le_mul_right (X P n) h3
  rw [cell_eq]
  change endReverse (site P r n H perm true) q H+4≤_
  omega

theorem stops_before_cell (P : Engines e η g h) (S : Twin.Space q r n g h)
    (hl : 2^H≤n+2) (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) :
    stop (layout P r n H perm) q H≤P.cell n := by
  have h := stops_before_spill P S hl perm
  omega

private theorem middleLow (S : Twin.Space q r n g h) (hg : 9≤g) :
    SlotsInit.stop r n≤lowKeys n ∧
    lowKeys n+4+2*(cols r n+25)≤Bank.ptr g n := by
  have h : SlotsInit.stop r n≤lowKeys n := SlotsInit.stop_le S.pos S.rank (by decide)
  have hr := S.rank
  have hn := S.pos.trans_le S.rank
  have aa : 3≤n+2 := by omega
  have hA : 12*(n+2)≤(n+2)^8 := by
    have h₀ := Nat.mul_le_mul_right (n+2) ((by decide : 12≤3^3).trans (Nat.pow_le_pow_left aa 3))
    rw [←pow_succ] at h₀
    exact h₀.trans (Nat.pow_le_pow_right (by omega) (show 4≤8 by decide))
  have hB : 100≤(n+2)^8 := (by decide : 100≤3^8).trans (Nat.pow_le_pow_left aa 8)
  have hC : 4+2*(cols r n+25)≤2*(n+2)^8 := by
    unfold cols
    omega
  have hg' := Nat.pow_le_pow_right (show 0<n+2 by omega) hg
  have mult := Nat.mul_le_mul_left ((n+2)^8) aa
  rw [show (n+2)^9=(n+2)^8*(n+2) from pow_succ _ _] at hg'
  unfold lowKeys Bank.ptr
  exact ⟨h,by omega⟩

/-- Instantiates every numerical-room field; no arena nonalias premise is
left. The fixed first-bank exponent is at least 9 (8 is reserved for the
low key directory). The only width premises concern the actual physical
lane count and that the existing counter cell fits a word. -/
theorem room (P : Engines e η g h) (S : Twin.Space q r n g h) (hg : 9≤g)
    (hL : 2^H≤b) (hW : 2^H≤logUnit (cols r n)) (hL' : 2^H≤n+2)
    (hq : 0<q) (hQ : q<2^b) (hF : P.cell n<2^b)
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) :
    Room P (layout P r n H perm) H b := by
  let Z := layout P r n H perm
  have hc : stop Z q H≤P.cell n := stops_before_cell P S hL' perm
  have hK := middleLow S hg
  have rright := below_right (H:=H) P S
  have hB := below_reverse (H:=H) P S
  have hX : n+2≤X P n := by
    unfold X Bank.ptr
    have he : 1≤edge P := by rw [edge_eq];have := S.right;omega
    simpa using Nat.pow_le_pow_right (n:=n+2) (by omega) he
  have hXbig : (n+2)^2≤X P n := by
    unfold X Bank.ptr
    have he : 2≤edge P := by rw [edge_eq];have := S.right;omega
    exact Nat.pow_le_pow_right (by omega) he
  have hqn : r+2^H<2^b ∧ cols r n+2^H<2^b := by
    rw [cell_eq] at hF
    have hm := Nat.mul_le_mul_right (X P n) (show 3≤n+2 by have := S.pos;have := S.rank;omega)
    have hn := S.rank
    have hs : 2*(n+2)≤(n+2)^2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    unfold cols
    omega
  have memBounds (x : Bool) : bankTop q r n H g h x≤(Z.data x).scan := by
    cases x
    · exact (Nat.le_add_right _ _).trans (rright.trans
        (((Nat.le_add_right _ 13).trans (Bank.raw_le _ _ _ _ _)).trans
          ((Nat.le_add_right _ _).trans hB)))
    · have hh : X P n≤2*X P n := by omega
      exact (Nat.le_add_right _ _).trans (hB.trans hh)
  have split : endReverse (Z.data false) q H≤(Z.data true).scan := by
    have h := (revSize P S hL' perm false).2.1
    change endReverse (site P r n H perm false) q H≤2*X P n
    change endReverse (site P r n H perm false) q H+4≤X P n+X P n at h
    omega
  have rfit : r+1<2^b := by have := Nat.two_pow_pos H;omega
  refine ⟨S,hL,hW,hQ,rfit,hK.1,?_,?_,?_,?_,?_,
    rright,hB,split,memBounds,primal_bound P S,?_,?_,?_,?_,?_,hc.trans hF.le⟩
  · change lowKeys n+4≤Bank.ptr g n
    omega
  · intro x
    change SlotsInit.stop r n≤lowMap r n x
    unfold lowMap
    omega
  · intro x
    change lowMap r n x+cols r n≤Bank.ptr g n
    cases x <;> simp [lowMap] <;> omega
  · intro x
    change SlotsInit.stop r n≤lowHeader r n x
    unfold lowHeader lowMap
    omega
  · intro x
    change lowHeader r n x+25≤Bank.ptr g n
    cases x <;> simp [lowHeader,lowMap] <;> omega
  · intro x
    exact le_rfl
  · intro x
    exact le_rfl
  · intro x
    change (Z.data x).scan≤Planes.endDst (Z.data x).base q H r (cols r n)
    unfold Planes.endDst Rect.endOf
    have h₀ : (Z.data x).scan≤(Z.data x).base := by
      change (Z.data x).scan≤(Z.data x).scan+r+(r+1)*Rows.stride r q (2^H)
      omega
    omega
  · intro x
    change bankTop q r n H g h x≤Planes.endDst (Z.data x).base q H r (cols r n)
    have h₀ : (Z.data x).scan≤(Z.data x).base := by
      change (Z.data x).scan≤(Z.data x).scan+r+(r+1)*Rows.stride r q (2^H)
      omega
    unfold Planes.endDst Rect.endOf
    exact (memBounds x).trans (by omega)
  · intro x
    let U := Z.data x
    have pre := src_before P S hL' x
    have above : X P n≤U.scan := by
      cases x <;> dsimp [U,Z,layout,site,reverseScan] <;> omega
    have hb₀ : U.scan≤U.base := by
      change U.scan≤U.scan+r+(r+1)*Rows.stride r q (2^H)
      omega
    have ht : U.tile=Planes.endDst U.base q H r (cols r n) := rfl
    have hb₁ : U.base≤U.tile := by rw [ht]; unfold Planes.endDst Rect.endOf;omega
    have hAll : U.tile+2^H≤P.cell n := by
      change (site P r n H perm x).tile+2^H≤P.cell n
      rw [←(revSize P S hL' perm x).1]
      cases x
      · have e : endReverse (Z.data false) q H≤(Z.data true).scan := split
        have l : (Z.data true).scan≤endReverse (Z.data true) q H :=
          (Nat.le_add_right _ _).trans (le_max_left _ _)
        exact e.trans (l.trans hc)
      · exact hc
    change Planes.Room b q _ U.base U.tile H r (cols r n)
    have hFit : U.tile+2^H≤2^b := hAll.trans hF.le
    have hUb : U.tile≤2^b := (Nat.le_add_right _ _).trans hFit
    have hDest : Planes.endDst U.base q H r (cols r n)≤2^b := ht ▸ hUb
    exact ⟨hq,hL,pre.trans (above.trans (hb₀.trans (hb₁.trans hUb))),
      hDest,hFit,hqn.1,hqn.2,.inl (pre.trans (above.trans hb₀)),
      .inl (pre.trans (above.trans (hb₀.trans hb₁))),.inl ht.ge⟩

def slabWidth (q n : ℕ) := (n+2)^(q+7)
def slabBase (P : Engines e η g h) (n slot : ℕ) := 2*X P n+slot*slabWidth q n

theorem slab_limit (P : Engines e η g h) (S : Twin.Space q r n g h) :
    slabBase P n 5+4≤P.cell n := by
  let A := n+2
  let B := slabWidth q n
  have hr := S.pos
  have hn := S.rank
  have hA : 3≤A := by unfold A;omega
  have hE : q+9≤edge P := by
    rw [edge_eq]
    have := S.right
    unfold Twin.grid Mirror.degree Start.degree
    omega
  have hB : 1≤B := Nat.one_le_pow _ _ (by omega)
  have h₀ : 9≤A^2 := Nat.pow_le_pow_left hA 2
  have h₁ := Nat.mul_le_mul_right B h₀
  have h₂ : A^(q+9)≤X P n := Nat.pow_le_pow_right (by omega) hE
  have he : A^2*B=A^(q+9) := by
    change A^2*A^(q+7)=A^(q+9)
    rw [←pow_add]
    congr 1
    omega
  rw [he] at h₁
  have h₃ := Nat.mul_le_mul_right (X P n) hA
  rw [cell_eq]
  change 2*X P n+5*B+4≤A*X P n
  omega

theorem slab_after_reverse (P : Engines e η g h) (S : Twin.Space q r n g h)
    (hL : 2^H≤n+2) (perm : Bool→Fin (cols r n) ≃ Fin (cols r n)) :
    stop (layout P r n H perm) q H≤slabBase P n 1 := by
  have h := (revSize P S hL perm true).2.2
  change _≤2*X P n+slabWidth q n at h
  change endReverse (site P r n H perm true) q H≤slabBase P n 1
  simpa [slabBase] using h

theorem vTranspose_fits (S : Twin.Space q r n g h) :
    cols r n*Rows.stride (r+1) q (2^H)≤slabWidth q n := by
  let A := n+2
  have hr := S.rank
  have hk : cols r n≤3*A := by unfold cols A;omega
  have hp : Rows.parts (r+1) (2^H)≤A :=
    (Rows.parts_le (Nat.two_pow_pos H)).trans (by unfold A;omega)
  have H := Nat.mul_le_mul hk (Nat.mul_le_mul_right q hp)
  rw [show 3*A*(A*q)=3*(q*(A*A)) by ring] at H
  apply le_trans H
  have h₃ := powRoom A q (by unfold A;have := S.pos;omega)
  change _≤A^(q+7)
  rw [show (10+12*q)*(A*A)=10*(A*A)+12*(q*(A*A)) by ring] at h₃
  omega

end WMI.PivotCache.TwinDual.PlaceFixed
