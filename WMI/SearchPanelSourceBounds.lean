import WMI.SearchPanelResources
import WMI.PivotReverseMirrorRoom

/-! Source endpoints are the physical caches already resident in the
Step, including the one-word two-packet read guard. The source side is
never prepacked per call, and no rows from the future path are known. -/
namespace WMI.Search.Build.PanelLease
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Search.Gather WMI.Search.Gather.Numeric
open WMI.PivotCache WMI.PivotCache.Seed WMI.PivotCache.TwinDual
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.CrossBlock
variable {F : Type} [Field F] {b q r n H g h limit k p y before : ℕ}
variable {enc : F ≃ Fin q} {η : ℝ} {P : Engines enc η g h}
variable {U : Site} {π : Bool→Fin (cols r n)≃Fin (cols r n)}
variable {book : Twin.Book F r n} {s : State b} {hb : 2^H≤b}

theorem parts_mono {L x y : ℕ} (hl : x≤y) : Rows.parts x L≤Rows.parts y L :=
  Nat.div_le_div_right (by omega)

theorem offset_packets {L c : ℕ} (pos : 0<L)
    (room : before*L+U.off+y≤c) (shape : Rows.parts y L=p+1) :
    before+p+1≤Rows.parts c L := by
  have yp : 0<y := by
    by_contra! h
    have eq : y=0 := by omega
    rw [eq,Rows.parts_zero pos] at shape
    omega
  obtain ⟨v,cut,nz,short⟩ := tail_of_width pos shape
  have eq : (before+p+1)*L=before*L+p*L+L := by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  unfold Rows.parts
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [eq]
  omega

theorem forward_source
    (R : Present P (VBank.Z P r n H π) book s H hb)
    (floor : TwinDual.stop (VBank.Z P r n H π) q H≤limit)
    (history : k≤r+1) (range : before*2^H+U.off+y≤cols r n)
    (form : Rows.parts y (2^H)=p+1) :
    ForwardSource (location (VBank.Z P r n H π) U q (2^H) g h before false)
      r k p q limit := by
  let L := 2^H
  let C := cols r n
  let raw := Bank.raw (Twin.side g h false) n
  let head := Mirror.head raw r
  let D := Rows.stride C q L
  have old := temp_low R floor false
  change Start.offset head q r C L≤limit at old
  have w : before+p+1≤Rows.parts C L := offset_packets (Nat.two_pow_pos H) range form
  have gc := Nat.mul_le_mul_right q w
  have X : before*q+(p+2)*q≤D+q := by
    change (before+p+1)*q≤D at gc
    have eql : before*q+(p+2)*q=(before+p+1)*q+q := by ring
    omega
  have leC : D≤C*q :=
    Nat.mul_le_mul_right q (Rows.parts_le (Nat.two_pow_pos _))
  have hC : r+1≤C := by unfold C cols;have := R.room.old.pos;omega
  have kq : k*q≤C*q := Nat.mul_le_mul_right q (history.trans hC)
  have kr : k*D≤(r+1)*(C*q) := Nat.mul_le_mul history leC
  have add : D≤(r+1)*D := Nat.le_mul_of_pos_left _ (by omega)
  have left := Start.right head q r
  have addr := Start.address head q r C
  have qs : q≤Start.spare q r := by unfold Start.spare;omega
  have eq₀ : Start.right head q r=head+r*Start.leftStride q r := rfl
  have eq₁ : Start.address head q r C=Start.right head q r+(r+1)*(C*q) := rfl
  have eq₂ : Start.offset head q r C L=Start.address head q r C+(r+1)*D+Start.spare q r := rfl
  refine ⟨?_,?_,?_⟩
  · have Q : C*q≤(r+1)*(C*q) := Nat.le_mul_of_pos_left _ (by omega)
    change head+r*Start.leftStride q r+k*q≤limit
    omega
  · change Start.right head q r+before*q+k*D+(p+2)*q≤limit
    omega
  · change Start.address head q r C+before*q+r*D+(p+2)*q≤limit
    rw [Nat.succ_mul] at eq₂
    omega

theorem extra_mirror (hn : r≤n) (pos : 0<r) :
    (cols r n+1)*Rows.stride r q (2^H)+q≤ReverseMirror.Place.unit q n := by
  let A := n+2
  let D := Rows.stride r q (2^H)
  have hc : cols r n+1≤3*A := by unfold A cols;omega
  have rA : r≤A := by unfold A;omega
  have hk : D≤A*q := Nat.mul_le_mul_right q ((Rows.parts_le (Nat.two_pow_pos _)).trans rA)
  have z := Nat.mul_le_mul hc hk
  rw [show 3*A*(A*q)=3*(q*(A*A)) by ring] at z
  have hq : q≤q*(A*A) := Nat.le_mul_of_pos_right _ (by unfold A;positivity)
  have hn : 0<n := by omega
  have alpha : 4*q≤A^(q+3) := by
    have Q : q≤A^q := (Nat.lt_two_pow_self (n:=q)).le.trans (Nat.pow_le_pow_left (by unfold A;omega) _)
    have J : 4≤A^3 := (by decide : 4≤3^3).trans (Nat.pow_le_pow_left (by unfold A;omega) _)
    calc
      4*q≤A^3*A^q := Nat.mul_le_mul J Q
      _=A^(q+3) := by rw [←pow_add,Nat.add_comm]
  have bound := Nat.mul_le_mul_right (A*A) alpha
  have equal : A^(q+3)*(A*A)=A^(q+5) := by rw [←pow_two,←pow_add]
  rw [equal,show 4*q*(A*A)=4*(q*(A*A)) by ring] at bound
  change (cols r n+1)*D+q≤A^(q+5)
  omega

theorem tall_source
    (R : VBank.Live P book s H hb π) (hL : 2^H≤n+2) (below : P.cell n≤limit)
    (history : k≤r+1) (range : before*2^H+U.off+y≤r)
    (form : Rows.parts y (2^H)=p+1) :
    TallSource
      (Tall.Fixed.site U (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n)
        (VBank.addr P n true) q r H before)
      (cols r n) y k p q limit H := by
  let L := 2^H
  let C := cols r n
  let D := Rows.stride r q L
  let V := ReverseV.stride r q H
  let SL := Start.leftStride q r
  let ul := ReverseMirror.Place.u P n
  let bb := ReverseMirror.Place.baseline P n
  let vt := VBank.addr P n true
  have old := R.axes.room.old
  have stay := ReverseMirror.Place.ordered R.axes.room hL
  have mx := ReverseMirror.Place.limit_cell P old
  have vmat := PlaceFixed.vTranspose_guard_fits (H:=H) old
  have roof := PlaceFixed.slab_limit P old
  have extra := extra_mirror (q:=q) (H:=H) old.rank old.pos
  have w : before+p+1≤Rows.parts r L := offset_packets (Nat.two_pow_pos H) range form
  have qlen := Nat.mul_le_mul_right q w
  have qextra : before*q+(p+2)*q≤D+q := by
    change (before+p+1)*q≤D at qlen
    have E : before*q+(p+2)*q=(before+p+1)*q+q := by ring
    omega
  have base : C*D+D+q≤ReverseMirror.Place.unit q n := by
    change (C+1)*D+q≤_ at extra
    rwa [Nat.add_mul,Nat.one_mul] at extra
  have vcols : Rows.parts k L*q≤V := Nat.mul_le_mul_right q (parts_mono history)
  have vroom : vt+C*V+V≤limit := by
    unfold vt C V
    simp only [VBank.addr,VBank.slot,ite_true,PlaceFixed.slabBase,ReverseV.stride,Nat.succ_mul] at vmat roof ⊢
    omega
  have row := Nat.mul_le_mul_right SL range
  have kslot : k*q≤SL := Nat.mul_le_mul_right q history
  have rowEq : ((before*L+U.off)+y)*SL=(before*L+U.off)*SL+y*SL := Nat.add_mul _ _ _
  rw [rowEq] at row
  have lowU := stay.2.1
  have E : ul+(r+1)*SL+3*ReverseMirror.Place.unit q n≤ReverseMirror.Place.limit P n := by
    change ul+(r+1)*SL≤ReverseMirror.Place.stage P n at lowU
    unfold ul ReverseMirror.Place.u ReverseMirror.Place.limit ReverseMirror.Place.stage ReverseMirror.Place.region at *
    omega
  have E' : bb+ReverseMirror.Place.unit q n≤ReverseMirror.Place.limit P n := by
    unfold bb ReverseMirror.Place.baseline ReverseMirror.Place.limit ReverseMirror.Place.region
    omega
  refine ⟨?_,?_,?_,rfl⟩
  · change ul+(before*L+U.off)*SL+y*SL+k*q≤limit
    rw [Nat.succ_mul] at E
    omega
  · change vt+C*V+Rows.parts k L*q≤limit
    omega
  · change bb+before*q+C*D+(p+2)*q≤limit
    omega

end WMI.Search.Build.PanelLease
