import WMI.PivotRegisterArchive
import WMI.PivotRegisterRack
import WMI.TwinOuterPins

/-!
# A fixed dual-epoch control word

The instructions in this module are independent of rank, the ground
set, success, and all retry lengths. The record of callbacks names
the remaining geometry-specific kernels. A trial job is proof data
for their cost and layout, never a machine input.
-/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

variable [DecidableEq F] {start input : State b}
open WMI.Search.Cut WMI.PivotCache.Twin.OuterPins

structure Calls where
  setup : Cmd
  left : Cmd
  right : Cmd
  repair : Cmd

abbrev Calls.query (C : Calls) (kd : ℕ) := online kd C.setup C.left C.right

def Calls.failure (C : Calls) (k y j : ℕ) :=
  Cmd.seq (Resume.code k) (.seq (jump k) (.seq C.repair (fresh k y j .miss)))

def Calls.cycle (C : Calls) (P : Engines e η g h) (kd y j : ℕ) :=
  body P kd y j (C.query kd) (C.failure P.reserve y j)

def Calls.program (C : Calls) (P : Engines e η g h) (kd y j : ℕ) :=
  Cmd.seq (.loop 143 (C.cycle P kd y j)) (TwinDual.boundary P kd)

def overhead (k kd y j r n : ℕ) :=
  kd+9+(22*r+29)+(k+47)+(k+16)+(16+2)+(k+67)+
    95*Stage.eventMax r (n+r)+cost k y j .win+2

def refresh (k y j r n : ℕ) :=
  k+50+4+cost k y j .miss+ResetMask.length r (n+r)

noncomputable def power (K : ℝ) (u : Solver.Phase m) (lo : ℕ) :=
  K * Real.sqrt ((u.liveEntry lo).accepted r u.q.labels.length : ℝ)

structure Work (P : Engines e η g h) (u : Solver.Phase m) (s : State b)
    (C : Calls) (y : ℕ) (K : ℝ) : Prop where
  trial : ∀ t, ArchiveStart P Z s t →
    ∃ J : Trials.Job, Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n)
      (keybase r n) (ptr y n) J C.setup C.left C.right ∧
    ∀ a, a≤r.log2+1 → (u.liveEntry (s.reg 141).val).accepted r u.q.labels.length=capAt r a →
      (∀ j<a,2^j<r) → (Trials.spent J (a+1) : ℝ) ≤ power K u (s.reg 141).val

variable {C : Calls} {K : ℝ}

theorem offer (W : Ready P Z H hb y j u B s) (addr : Z.keys=Bank.ptr kd n)
    (load : Work (Z:=Z) P u s C y K) (entry : u.dispatch=some (cap,es)) :
    ∃ D : Delivery (n:=n) P (C.query kd) s u, Reserved D Z H ∧ D.lo=(s.reg 141).val ∧
      ((hitFee D y j + 2 : ℕ) : ℝ) ≤ (overhead P.reserve kd y j r n:ℝ) +
        power K u (s.reg 141).val ∧
      missFee D H kd ≤ (overhead P.reserve kd y j r n:ℝ) +
        power K u (s.reg 141).val + boundaryFee P r n H kd := by
  obtain ⟨t,go,tag⟩ := shielded W addr
  obtain ⟨J,L,price⟩ := load.trial t tag
  obtain ⟨D,a,eq,_,_,S,bill,bound,accept,failed⟩ := submit W go tag L
  have paid := price a bound accept failed
  have high := u.receipt_size entry W.packed.room.old.pos
  rw [W.phase.labels,Solver.length] at high
  have len := (u.live_total W.packed.room.old.pos D.cur entry).2.2
  have size : (answer (u.liveEntry D.lo).tape).length ≤ Stage.eventMax r (n+r) := by
    rw [len,List.length_append] at high
    omega
  have ok : hitFee D y j+2 ≤ overhead P.reserve kd y j r n+Trials.spent J (a+1) := by
    unfold hitFee parserFee preparationFee overhead;omega
  have dark : parserFee D + 2 + (P.reserve+49+28*(answer (u.liveEntry D.lo).tape).length)
      ≤ overhead P.reserve kd y j r n+Trials.spent J (a+1) := by
    unfold parserFee preparationFee overhead;omega
  refine ⟨D,S,eq,?_,?_⟩
  · exact (Nat.cast_le (α:=ℝ) |>.mpr ok).trans (by rw [Nat.cast_add];gcongr)
  · have k := Nat.cast_le (α:=ℝ) |>.mpr dark
    unfold missFee
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add (overhead _ _ _ _ _ _),Nat.cast_ofNat] at k
    rw [add_right_comm (parserFee D:ℝ) (boundaryFee P r n H kd) 2,
      add_right_comm ((parserFee D:ℝ)+2) (boundaryFee P r n H kd)]
    exact add_le_add (k.trans (add_le_add le_rfl paid)) le_rfl

end WMI.PivotCache.Rebase.Register
