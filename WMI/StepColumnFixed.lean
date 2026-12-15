import WMI.StepColumnDescriptor
import WMI.PivotTwinStart

/-! # Native paired recode from fixed tier addresses
Only the two sorted permanent forward tapes have to be provided by the
preceding radix steps. No descriptor contents are preloaded. -/
namespace WMI.PivotCache.TwinDual.Recode.Place
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Contract
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {s t : State b} {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h}
  {B : Book F r n} {π ord : Bool → Fin (cols r n) ≃ Fin (cols r n)} {hb : 2^H≤b}

def exponent (P : Engines e η g h) := P.tier (q+25)
def startAt (P : Engines e η g h) (n : ℕ) := Bank.ptr (exponent P) n

theorem numerical (R : Room P (PlaceFixed.layout P r n H π) H b)
    (lo : stop (PlaceFixed.layout P r n H π) q H≤P.cell n)
    (hi : Bank.ptr (exponent P+3) n<2^b) :
    Extents (startAt P n) q H r n ∧ 5*cols r n≤startAt P n ∧
      stop (PlaceFixed.layout P r n H π) q H≤startAt P n ∧ 10*startAt P n<2^b := by
  have J : q+8≤exponent P := by unfold exponent Engines.tier;omega
  have L : 2^H≤3*(n+2) := by
    have lh := R.width
    have hr := R.old.rank
    have C : 0<cols r n+2 := by omega
    have h := (Nat.log2_lt (Nat.ne_of_gt C)).mpr Nat.lt_two_pow_self
    unfold logUnit Seed.cols at lh
    unfold Seed.cols at h
    omega
  obtain ⟨E,W⟩ := extents r n q H (exponent P) R.old.pos R.old.rank L J
  have low : P.cell n≤startAt P n := by
    unfold Engines.cell startAt Bank.ptr exponent Engines.tier Engines.reserve
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have wide : 10*startAt P n≤Bank.ptr (exponent P+3) n := by
    unfold startAt Bank.ptr
    rw [pow_add,Nat.mul_comm 10]
    apply Nat.mul_le_mul_left
    exact (show 10≤3^3 by decide).trans (Nat.pow_le_pow_left (by have := R.old.rank;have := R.old.pos;omega) _)
  exact ⟨E,W,lo.trans low,wide.trans_lt hi⟩

def fixedCode (P : Engines e η g h) :=
  Cmd.seq (descriptorCode (exponent P) q g h) (Recode.command q)

def fixedFee (P : Engines e η g h) (H r n : ℕ) :=
  g+h+2*exponent P+258+2*ColumnRecode.debit q H r (cols r n)

theorem fixed_exec
    (C : Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb) (empty : B.Empty)
    (lo : stop (PlaceFixed.layout P r n H π) q H≤P.cell n)
    (hi : Bank.ptr (exponent P+3) n<2^b)
    (L : s.reg 247=word b (2^H)) (D : s.reg 246=word b H)
    (FW : ∀ x, Position.Forward s (slabs (startAt P n) x).fwd (ord x)) :
    ∃ t k, Exec (fixedCode P) s k t ∧ k≤fixedFee P H r n ∧
      Cold.Primal P (PlaceFixed.layout P r n H ord) B t H hb ∧
      ∀ z : Word b, (z.val<startAt P n ∨ startAt P n+32≤z.val) →
        OffSide (PlaceFixed.layout P r n H π) false (slabs (startAt P n) false) q H g h z.val →
        OffSide (PlaceFixed.layout P r n H π) true (slabs (startAt P n) true) q H g h z.val →
        t.mem z=s.mem z := by
  have ⟨E,_,near,wide⟩ := numerical C.room lo hi
  let A := startAt P n
  let Z := PlaceFixed.layout P r n H π
  let J := exponent P
  have fit : A+32≤2^b := by have := E.small;omega
  obtain ⟨u,go,Des,ptr,_,_,F₀⟩ := descriptor_exec (J:=J) C L D near fit
  have C' := C.keep (t:=u) (fun x l => F₀ x (.inl (l.trans_le
    ((C.room.scanOrder false).trans ((C.room.revStop false).trans near)))))
  have fw (x : Bool) : Position.Forward u (slabs A x).fwd (ord x) := by
    intro j
    have jt := j.isLt
    have mx : cols r n≤A := E.labels
    have small : (slabs A x).fwd+j.val<2^b := by cases x <;> simp [slabs] <;> omega
    have ext : A+32≤(word b ((slabs A x).fwd+j.val)).val := by
      rw [word_exact small]
      have sz := E.small
      cases x <;> simp [slabs] <;> omega
    exact (F₀ _ (.inr ext)).trans (FW x j)
  obtain ⟨t,k,run,pay,new,_,F₁⟩ := Recode.exec (geometry C.room E near wide (η':=ord)) ptr C' Des fw empty
  refine ⟨t,(g+h+2*J+182)+k,.seq go run,?_,?_,fun x hx h₀ h₁ => (F₁ x h₀ h₁).trans (F₀ x hx)⟩
  · change _≤g+h+2*J+258+2*ColumnRecode.debit q H r (cols r n)
    omega
  · have eq : withOrder Z ord=PlaceFixed.layout P r n H ord := by
      unfold withOrder PlaceFixed.layout
      congr
    rw [←eq]
    exact new

end WMI.PivotCache.TwinDual.Recode.Place
