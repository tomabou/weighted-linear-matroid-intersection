import WMI.PivotRebaseSafety
import WMI.GXEditMeaning

/-!
# Flat endpoint and objective slices across a digit

These use the same four-word, alternating-side records as the key
editor and repricer. The full matching and next-digit reset see only
the two price cells in each ordinary pair; priority, distance and edit
bits need not be normalized before this hand-off.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace WMI.GX
open WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link.Edit (enc_dec)
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n d i g h y : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}
  {u : Solver.Phase m}

structure Values (m : Match a d (i+1)) (s : State b) : Prop where
  obj : ∀ j, (s.mem (word b ((First.layout r n).obj+Prepare.idx j))).val =
    encodeInt (Prepare.padded a d j)
  wt : ∀ j, Signed.dec (s.mem (word b ((First.layout r n).wt+Prepare.idx j))) =
    (round m).w j

structure Marks (u : Solver.Phase m) (s : State b) : Prop where
  lp : ∀ j, Signed.dec (s.mem (word b ((First.layout r n).key+8*Prepare.idx j))) =
    u.x (.inl j)
  rp : ∀ j, Signed.dec (s.mem (word b ((First.layout r n).key+8*Prepare.idx j+4))) =
    -u.y (.inl j)

structure Sheet (u : Solver.Phase m) (s : State b) : Prop where
  data : Values m s
  keys : Marks u s

theorem Sheet.keep (H : Sheet u s) (fit : Slots.base r n + 10*r < 2^b)
    (mem : ∀ z : Word b, z.val < Slots.base r n → t.mem z=s.mem z) : Sheet u t := by
  have read (j : ℕ) (hj : j < Slots.base r n) : t.mem (word b j)=s.mem (word b j) :=
    mem _ (by rw [word_exact (by omega)];exact hj)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    intro j
    have := Link.label_lt j
    rw [read _ (by simp only [Slots.base,First.layout];omega)]
  · exact H.data.obj j
  · exact H.data.wt j
  · exact H.keys.lp j
  · exact H.keys.rp j

theorem Armed.sheet (H : Armed P ha hb y m s) (C : Config P n b) : Sheet (initial m) s := by
  have fit := Seed.space ha.1 (C.low ha).2
  cases H.scalar with
  | cold R =>
    have I := Boot.image ha R fit.2.2.2 (C.alphabet.trans Nat.lt_two_pow_self.le)
    exact ⟨⟨fun j => (I.weights j).1,fun j => (I.weights j).2.1⟩,
      ⟨fun j => (I.keys (.inl j)).1.price,fun j => (I.keys (.inl j)).2.price⟩⟩
  | warm R fr =>
    apply Sheet.keep _ fit.1 (fun z hz => fr _ (hz.trans_le (Nat.le_add_right _ _)))
    exact ⟨⟨fun j => (R.weights j).1,fun j => (R.weights j).2.1⟩,
      ⟨fun j => (R.keys (.inl j)).1.price,fun j => (R.keys (.inl j)).2.price⟩⟩

theorem Sheet.close (H : Sheet u s) (full : u.state.deficit=0) :
    Scalar s (Solver.close m u full) := by
  have aux {W W' : Fin n ⊕ Fin r → ℤ} (h : W = W')
      (v : GX.Perfect (GX.pad a.left) (GX.pad a.right) W') :
      ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr v).u = v.u ∧
      ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr v).v = v.v := by
    cases h
    exact ⟨rfl,rfl⟩
  have he := aux (round_goal m).symm (u.q.hp.finish full)
  refine ⟨H.data.obj,?_,?_,?_⟩
  · intro j
    rw [←round_goal m,←H.data.wt j,enc_dec]
  · intro j
    rw [show (Solver.close m u full).u = (u.q.hp.finish full).u from he.1]
    change s.mem _ = Signed.enc b (u.x (.inl j))
    rw [←H.keys.lp j,enc_dec]
  · intro j
    rw [show (Solver.close m u full).v = (u.q.hp.finish full).v from he.2]
    change s.mem _ = Signed.enc b (-u.y (.inl j))
    rw [←H.keys.rp j,enc_dec]

def decorate (m : Match a d (i+1)) (M : Loop.Location m b) : Loop.Location m b :=
  { M with image := fun u B s => M.image u B s ∧ Stamp u ∧ Sheet u s }

theorem posted {M : Loop.Location m b} {T : Book F r n}
    (ha : a.admissible d)
    (H : Loop.Final P (decorate m M) (Seed.index r n) finSumFinEquiv finSumFinEquiv
      (word b i) hb u T s) (C : Config P n b) (R : Range r n d b)
    (A : Active m) (full : u.state.deficit=0) :
    Active (Solver.close m u full) ∧ Scalar s (Solver.close m u full) ∧
    Room b i (Solver.close m u full) := by
  obtain ⟨v,B,S,unchanged,_⟩ := H.state
  obtain ⟨_,stamp,keys⟩ := S.image
  have fit := (Seed.space ha.1 (C.low ha).2).1
  have lo : Slots.base r n ≤ ptr g n := by
    have hd : SlotsInit.stop r n ≤ ptr g n := H.packed.space.low false
    unfold SlotsInit.stop limit second Seed.first at hd
    omega
  have next := stamp.advance ha.1 A full
  exact ⟨next,(keys.keep fit (fun z hz => unchanged z (.inl (hz.trans_le lo)))).close full,
    next.room ha R⟩

end WMI.PivotCache.Rebase
