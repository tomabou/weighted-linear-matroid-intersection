import WMI.PivotReverseEager
import WMI.PivotTwinIssue

/-! Addresses and state relation for the dual-view numerical queue. The
primal bank books and public slot order are the existing GX Book. The
two physical permutations are frozen throughout one Step. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b}

structure Site (r n : ℕ) where
  perm : Fin (cols r n) ≃ Fin (cols r n)
  map : ℕ
  headerAddr : ℕ
  scan : ℕ
  u : ℕ
  base : ℕ
  tile : ℕ

structure Layout (r n : ℕ) where
  data : Bool→Site r n
  keys : ℕ

def start (g h n : ℕ) (x : Bool) := Bank.ptr (side g h x) n
def bankTop (q r n H g h : ℕ) (x : Bool) :=
  Bank.top (Bank.raw (side g h x) n) q r (cols r n) (2^H)
def bankEnd (P : Engines e η g h) (r n H : ℕ) (x : Bool) :=
  bankTop q r n H g h x+(n+2)^(P.lease x)
def endReverse (S : Site r n) (q H : ℕ) :=
  max (S.scan+r) (max (S.u+(r+1)*Rows.stride r q (2^H))
    (max (Planes.endDst S.base q H r (cols r n)) (S.tile+2^H)))
def stop (Z : Layout r n) (q H : ℕ) := endReverse (Z.data true) q H

def metaImage (Z : Layout r n) (s : State b) : Prop :=
  ∀ x : Bool, s.mem (word b (Z.keys+(if x then 2 else 0)))=word b (Z.data x).map ∧
    s.mem (word b (Z.keys+(if x then 2 else 0)+1))=word b (Z.data x).headerAddr

structure Room (P : Engines e η g h) (Z : Layout r n) (H b : ℕ) : Prop where
  old : Twin.Space q r n g h
  hB : 2^H≤b
  width : 2^H≤logUnit (cols r n)
  qfit : q<2^b
  rfit : r+1<2^b
  keylow : SlotsInit.stop r n≤Z.keys
  keyhigh : Z.keys+4≤start g h n false
  mapLow : ∀ x, SlotsInit.stop r n≤(Z.data x).map
  mapHi : ∀ x, (Z.data x).map+cols r n≤start g h n false
  metaLow : ∀ x, SlotsInit.stop r n≤(Z.data x).headerAddr
  metaHi : ∀ x, (Z.data x).headerAddr+25≤start g h n false
  nativeGap : bankEnd P r n H false≤start g h n true
  reverseGap : bankEnd P r n H true≤(Z.data false).scan
  split : endReverse (Z.data false) q H≤(Z.data true).scan
  ts : ∀ x, bankTop q r n H g h x≤(Z.data x).scan
  ts' : ∀ x, bankTop q r n H g h x≤(n+2)^Twin.grid q (side g h x)
  pack : ∀ x, (Z.data x).scan+r≤(Z.data x).u
  ut : ∀ x, (Z.data x).u+(r+1)*Rows.stride r q (2^H)≤(Z.data x).base
  temp : ∀ x, (Z.data x).scan≤(Z.data x).tile
  tm : ∀ x, bankTop q r n H g h x≤(Z.data x).tile
  planes : ∀ x, Planes.Room b q (ReverseRefresh.src (side g h x) n q r (cols r n))
    (Z.data x).base (Z.data x).tile H r (cols r n)
  fit : stop Z q H≤2^b

variable {Z : Layout r n}

structure One (e : F ≃ Fin q) (B : Book F r n) (s : State b) (Z : Layout r n)
    (g h H : ℕ) (hb : 2^H≤b) (x : Bool) : Prop where
  packed : Bank.Suspended e (CrossBlock.permute (Z.data x).perm (B.cache x)) s
      (Nat.two_pow_pos H) hb (side g h x) n
  u : ReverseU.Image e (CrossBlock.permute (Z.data x).perm (B.cache x)) s
    (Z.data x).u (2^H) (Nat.two_pow_pos H) hb
  base : CrossBlock.BaseTranspose e (CrossBlock.permute (Z.data x).perm (B.cache x)) s
    (Z.data x).base (2^H) (Nat.two_pow_pos H) hb
  labels : Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels
  pos : Position.Image s (Z.data x).map (Z.data x).perm
  append : ReverseMove.Header s (Z.data x).headerAddr (Bank.raw (side g h x) n)
    (Z.data x).scan (Z.data x).u r q (2^H)
  refresh : ReverseEager.Meta s (Z.data x).headerAddr (Z.data x).base (Z.data x).tile H
  eval : (B.cache x).eval=(B.layout x).A

structure Present (P : Engines e η g h) (Z : Layout r n) (B : Book F r n) (s : State b)
    (H : ℕ) (hb : 2^H≤b) : Prop where
  room : Room P Z H b
  rows : s.mem (word b 0)=word b r
  cols : Bank.Header s n
  keys : metaImage Z s
  one : ∀ x, One e B s Z g h H hb x

def Off (start stop x : ℕ) := x<start ∨ stop≤x

def Protected (P : Engines e η g h) (Z : Layout r n) (H : ℕ) (x : Bool) (s t : State b) : Prop :=
  ∀ a : Word b, Off (SlotsInit.index x r n) (SlotsInit.inv x r n+cols r n) a.val →
    Off (start g h n x) (bankEnd P r n H x) a.val →
    Off (Z.data x).scan (endReverse (Z.data x) q H) a.val → t.mem a=s.mem a

theorem Room.start_le (_R : Room P Z H b) (x : Bool) : start g h n false≤start g h n x := by
  exact P.low x n

theorem Room.bankOrder (_R : Room P Z H b) (x : Bool) : start g h n x≤bankEnd P r n H x :=
  (Nat.le_add_right _ _).trans ((Bank.raw_le _ _ _ _ _).trans (Nat.le_add_right _ _))

theorem Room.scanOrder (_R : Room P Z H b) (x : Bool) : (Z.data x).scan≤endReverse (Z.data x) q H :=
  (Nat.le_add_right _ _).trans (le_max_left _ _)

theorem Room.bankStop (R : Room P Z H b) (x : Bool) : bankEnd P r n H x≤stop Z q H := by
  have high : bankEnd P r n H true≤stop Z q H :=
    R.reverseGap.trans ((R.scanOrder false).trans (R.split.trans (R.scanOrder true)))
  cases x
  · exact R.nativeGap.trans ((R.bankOrder true).trans high)
  · exact high

theorem Room.revStop (R : Room P Z H b) (x : Bool) : endReverse (Z.data x) q H≤stop Z q H := by
  cases x
  · exact R.split.trans (R.scanOrder true)
  · exact le_rfl

theorem Room.prior (R : Room P Z H b) (x : Bool) : start g h n false≤(Z.data x).scan :=
  (R.start_le x).trans ((Nat.le_add_right _ _).trans ((Bank.raw_le _ _ _ _ _).trans (R.ts x)))

theorem Room.base_end (_R : Room P Z H b) (x : Bool) :
    (Z.data x).base+(cols r n)*Rows.stride r q (2^H)≤endReverse (Z.data x) q H := by
  have cover := Rect.cover (cols r n) (2^H) (Nat.two_pow_pos H)
  have mono := Nat.mul_le_mul_right (Rows.stride r q (2^H)) cover
  have fit : (Z.data x).base+(cols r n)*Rows.stride r q (2^H)≤Planes.endDst (Z.data x).base q H r (cols r n) := by
    change (Z.data x).base+cols r n*Rows.stride r q (2^H) ≤
      (Z.data x).base+(Rows.parts (cols r n) (2^H)*2^H+1) * Rows.stride r q (2^H)+q
    rw [Nat.succ_mul]
    omega
  exact fit.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem Room.u_end (_R : Room P Z H b) (x : Bool) :
    (Z.data x).u+(r+1)*Rows.stride r q (2^H)≤endReverse (Z.data x) q H :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem Room.primalApart (R : Room P Z H b) {x y : Bool} (ne : y≠x) {a : ℕ}
    (lo : start g h n y≤a) (hi : a<bankEnd P r n H y) :
    Off (start g h n x) (bankEnd P r n H x) a := by
  cases x <;> cases y
  · contradiction
  · exact Or.inr (R.nativeGap.trans lo)
  · exact Or.inl (hi.trans_le R.nativeGap)
  · contradiction

theorem Room.reverseApart (R : Room P Z H b) {x y : Bool} (ne : y≠x) {a : ℕ}
    (lo : (Z.data y).scan≤a) (hi : a<endReverse (Z.data y) q H) :
    Off (Z.data x).scan (endReverse (Z.data x) q H) a := by
  cases x <;> cases y
  · contradiction
  · exact Or.inr (R.split.trans lo)
  · exact Or.inl (hi.trans_le R.split)
  · contradiction

theorem Room.bank_before_reverse (R : Room P Z H b) (x y : Bool) :
    bankEnd P r n H x≤(Z.data y).scan := by
  have h₀ : bankEnd P r n H x≤bankEnd P r n H true := by
    cases x
    · exact R.nativeGap.trans (R.bankOrder true)
    · exact le_rfl
  have h₁ : (Z.data false).scan≤(Z.data y).scan := by
    cases y
    · exact le_rfl
    · exact (R.scanOrder false).trans R.split
  exact h₀.trans (R.reverseGap.trans h₁)

theorem labelsApart {x y : Bool} (ne : y≠x) {a : ℕ}
    (lo : SlotsInit.index y r n≤a) (hi : a<SlotsInit.inv y r n+cols r n) :
    Off (SlotsInit.index x r n) (SlotsInit.inv x r n+cols r n) a := by
  cases x <;> cases y
  · contradiction
  · exact Or.inr (by simp [SlotsInit.inv,SlotsInit.index] at lo ⊢; omega)
  · exact Or.inl (by simp [SlotsInit.inv,SlotsInit.index] at hi ⊢; omega)
  · contradiction

theorem protected_meta (R : Room P Z H b) {x : Bool} (fr : Protected P Z H x s t)
    (a : Word b) (lo : SlotsInit.stop r n≤a.val) (hi : a.val<start g h n false) :
    t.mem a=s.mem a := by
  have lab := (SlotsInit.bounds x r n).2
  apply fr a (Or.inr (by unfold SlotsInit.inv;omega)) (Or.inl (hi.trans_le (R.start_le x)))
    (Or.inl (hi.trans_le (R.prior x)))

theorem protected_high (R : Room P Z H b) {x : Bool} (fr : Protected P Z H x s t)
    (a : Word b) (hi : stop Z q H≤a.val) : t.mem a=s.mem a := by
  have lab := (SlotsInit.bounds x r n).2
  have l := R.old.low x
  have c := (R.bankOrder x).trans ((R.bankStop x).trans hi)
  exact fr a (Or.inr (by unfold SlotsInit.inv; change SlotsInit.stop r n≤start g h n x at l;omega))
    (Or.inr ((R.bankStop x).trans hi)) (Or.inr ((R.revStop x).trans hi))

theorem Protected.trans {x : Bool} {v : State b} (p : Protected P Z H x s t)
    (q' : Protected P Z H x t v) : Protected P Z H x s v :=
  fun a h₀ h₁ h₂ => (q' a h₀ h₁ h₂).trans (p a h₀ h₁ h₂)

end WMI.PivotCache.TwinDual
