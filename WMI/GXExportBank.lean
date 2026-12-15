import WMI.GXSelectField
import WMI.GXFormJump

/-! # Post-flush numerical image in the actual free-slot order -/
namespace WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

def ids (Z : TwinDual.Layout r n) (B : Twin.Book F r n) (side : Bool) :=
  fun j : Fin (n+r) => (Z.data side).perm.symm ((B.layout side).free j)

def addr (r n : ℕ) (side : Bool) := SlotsInit.index side r n+r

def view (u : Solver.Phase m) (side : Bool) := if side then u.q.v₁ else u.q.v₀

def values (u : Solver.Phase m) (side : Bool) :=
  fun (i : Fin (n+r)) (j : Fin r) => (view u side).grid j (finSumFinEquiv.symm i)

theorem loaded (I : Present P Z B s H hb) (side : Bool) :
    Select.Input s (addr r n side) (Z.data side).map (n+r) (Seed.cols r n) (ids Z B side) := by
  intro i
  refine ⟨(B.layout side).free i,?_,(I.one side).pos.inverse _⟩
  rw [addr,Nat.add_assoc]
  exact (I.one side).labels.fwd (.inr i)

theorem current (I : Present P Z B s H hb) (empty : B.Empty) (O : Official B u)
    (side : Bool) (j : Fin r) (i : Fin (n+r)) :
    (CrossBlock.permute (Z.data side).perm (B.cache side)).base j (ids Z B side i) =
      values u side i j := by
  have V : Twin.View (Seed.index r n) finSumFinEquiv (B.layout side) (view u side) := by
    cases side
    · exact O.left
    · exact O.right
  have hc : (B.cache side).history=[] := List.length_eq_zero_iff.mp (empty side)
  have eq : (B.cache side).base=(B.layout side).A := by
    rw [←(I.one side).eval]
    ext l v; simp [Cache.eval,hc]
  rw [CrossBlock.permute_base,ids,Equiv.apply_symm_apply,eq]
  have free := V.free (finSumFinEquiv.symm i)
  rw [Equiv.apply_symm_apply] at free
  rw [free,V.field]
  rfl

theorem extract (I : Present P Z B s H hb) (empty : B.Empty) (O : Official B u)
    (a : Select.Args s (addr r n side) (Z.data side).map (Z.data side).base
      (Rows.stride r q (2^H)) p (n+r))
    (low : stop Z q H ≤ p) (fit : p+(n+r)*Rows.stride r q (2^H) ≤ 2^b) :
    ∃ t, Exec Select.grid s (Select.ticks (n+r) (Rows.stride r q (2^H))) t ∧
      Gather.Outside s t p ((n+r)*Rows.stride r q (2^H)) ∧
      Planes.FieldImage e t p H (n+r) r hb (values u side) := by
  have R := I.room
  have ha := ((SlotsInit.bounds side r n).2.trans R.slots_low).trans low
  have hb' : 0 < n+r := by have := R.old.pos;omega
  have src := (R.base_end side).trans ((R.revStop side).trans low)
  have hh : Rows.stride r q (2^H) < 2^b := by
    have he := Nat.le_mul_of_pos_left (Rows.stride r q (2^H)) hb'
    have hp : 0<p := (R.old.header.trans_le ((Nat.le_add_right _ _).trans
      (R.slots_low.trans low))).le
    omega
  have room : Select.Room b (addr r n side) (Z.data side).map (Z.data side).base
      (Rows.stride r q (2^H)) p (n+r) (Seed.cols r n) := by
    have upper := R.slots_low.trans low
    have less := R.old.header
    have count := R.old.pos
    refine ⟨?_,(R.mapHi side).trans ((R.bankOrder false).trans ((R.bankStop false).trans low)),
      src,fit,?_,hh⟩
    · unfold addr
      unfold SlotsInit.inv Seed.cols at ha
      omega
    · unfold SlotsInit.stop Seed.cols at upper
      omega
  obtain ⟨t,go,mem,data⟩ := Select.matrix e (ids Z B side) a room (loaded I side)
    (CrossBlock.permute (Z.data side).perm (B.cache side)).base hb (I.one side).base
  exact ⟨_,go,mem,fun i j => (current I empty O side j i) ▸ data i j⟩

end WMI.PivotCache.Rebase.Register.Export
