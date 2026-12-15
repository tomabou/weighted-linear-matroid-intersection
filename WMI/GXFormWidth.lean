import WMI.GXFormAdjust
import WMI.PivotRegisterRack

/-! # Numerical capacity of the full refresh, at the actual width -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

theorem mate_range (ha : A.admissible d) (R : Range r n d b) (act : Active m)
    (U : Stamp u) (es : List Event) (l : Solver.Ground n r) (bit : Bool) :
    5*r+1+(Mate.distance (round m) (Plate.costAt u es false)
      (Plate.costAt u es true) l bit).toNat < 2^b := by
  have wt : ((round m).w l).natAbs ≤ First.top r n d := by
    rw [round_goal]
    exact (Step.signedPrefix_magnitude _ _).trans (Prepare.padded_bound ha.2.2.1 ha.1 _)
  have hl : lengthBits r n d-(i+1)+1 ≤ lengthBits r n d := by have := act.1;omega
  have px := R.price hl
  rw [←envelope_step] at px
  have h := R.top
  have hr := ha.1
  have delta := U.delta
  obtain ⟨sx,sy⟩ := U.small (.inl l)
  have hx := Stage.editedLeft_le (s:=u.state) (p:=u.p) (es:=es) u.x (.inl l)
  have hy := Stage.editedRight_le (s:=u.state) (p:=u.p) (es:=es) u.y (.inl l)
  simp only [Mate.distance,Plate.costAt,Bool.false_eq_true,ite_false,ite_true,Bits.Mate.len]
  omega

theorem form_width (old : Twin.Space q r n g h)
    (fit : ptr (P.tier (q+16)) n < 2^b) :
    Lane.planes r ≤ b ∧ Radix.baseBits (2*(n+r+r))*8 ≤ b := by
  have hr := old.pos
  have hn := old.rank
  have high : 24 ≤ P.tier (q+16) := by
    unfold Engines.tier Bank.next
    have := old.right;omega
  have cap : 2^((n+2).log2*24) < 2^b := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n+2≠0)) _).trans_lt
      ((Nat.pow_le_pow_right (by omega) high).trans_lt fit)
  have span : (n+2).log2*24 < b := Nat.lt_of_not_ge (fun h =>
    cap.not_ge (Nat.pow_le_pow_right (by decide) h))
  have hp : 1 ≤ (n+2).log2 := by
    by_contra! h
    have h' : (n+2).log2 = 0 := by omega
    have ht := Nat.lt_log2_self (n:=n+2)
    rw [h'] at ht;omega
  have less (x : ℕ) (hx : x≠0) (le : x≤6*n) : x.log2 < (n+2).log2+4 := by
    apply (Nat.log2_lt hx).mpr
    rw [pow_add]
    have ht := Nat.lt_log2_self (n:=n+2)
    omega
  have hs := less (5*r+1) (by omega) (by omega)
  have hh : (2*(n+r+r)).log2+1 ≤ 3*(n+2).log2 := by
    by_cases lo : (n+2).log2 < 2
    · have e : (n+2).log2 = 1 := by omega
      have ht := Nat.lt_log2_self (n:=n+2)
      rw [e] at ht
      have : n=1 := by omega
      have : r=1 := by omega
      subst n r
      decide
    · have := less (2*(n+r+r)) (by omega) (by omega)
      omega
  unfold Lane.planes Radix.baseBits
  omega

theorem Jumped.setup (J : Jumped P Z H hb u z es B s) (U : Stamp u) :
    ∃ f, Form.Setup u es (keybase r n) (space P r n) (First.layout r n).wt f
      (Atlas.sources r n) s := by
  obtain ⟨f,R⟩ := J.base
  have len : u.q.labels.length=n+r := by rw [U.labels,Solver.length]
  refine ⟨f,⟨J.rows,by rw [len];exact J.labels,J.top,J.scratch,J.prices,J.left,J.right,J.weight⟩,
    R,?_,J.weights⟩
  apply le_trans _ R.fit
  rw [len]
  unfold keybase First.layout;dsimp;omega

end WMI.PivotCache.Rebase.Register
