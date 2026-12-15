import WMI.PivotRegisterInstall
import WMI.PivotTwinDualStepBill
import WMI.PivotTwinLoop

/-!
# One epoch controller, with explicit loader and ordered rebase contracts

The loader must discharge the per-trial geometric setup conditions and
bound all failed and accepted attempts at the actual cap index. The
restart program must turn the edited, exhausted pair into newly ordered
*forward* data; it receives no alternative labels or answer tape. These
are formal parameters here, not a claim that they have been implemented.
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

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n}

def Calls.paired (C : Calls) (P : Engines e η g h) : Calls :=
  { C with repair := .seq C.repair (Cold.Enter.code P) }

abbrev lap (C : Calls) (P : Engines e η g h) (y j : ℕ) := (C.paired P).cycle P 8 y j
abbrev loopCode (C : Calls) (P : Engines e η g h) (y j : ℕ) := (C.paired P).program P 8 y j

structure Services (G : Directory P m b H) (C : Calls) (hb : 2^H≤b)
    (y j : ℕ) (K R : ℝ) : Prop where
  input : A.admissible d
  phase : Active m
  bounds : Range r n d b
  width : P.Fits n b
  spatial : Cap P r n H b y
  text : (loopCode C P y j).span<2^b
  nonneg : 0≤K
  reload : 0≤R
  job : ∀ {orig Z u B s}, Live G orig Z hb y j u B s → 0<u.state.deficit →
    Work (Z:=Z) P u s C y K
  sort : ∀ {Z} {u z : Solver.Phase m} {cap es B orig s}, u.Restart z cap es → Stamp u →
    Jumped P Z H hb u z es B s → G.ok Z u s.mem → Image orig s (P.cell n) →
    ∃ T perm t k, Exec C.repair s k t ∧ (k:ℝ)≤R ∧ Forward G orig hb z T perm t ∧
      t.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧
      ∀ x : Word b, x.val<keybase r n → t.mem x=s.mem x

noncomputable def fixedFee (P : Engines e η g h) (r n H y j : ℕ) (R : ℝ) :=
  boundaryFee P r n H 8+R+((P.reserve+50+4+activateFee P r n H y j .miss:ℕ):ℝ)

noncomputable def weight (P : Engines e η g h) (y j : ℕ) (K : ℝ)
    (u : Solver.Phase m) (lo : ℕ) :=
  (overhead P.reserve 8 y j r n:ℝ) + power K u lo

theorem Services.small (D : Services G C hb y j K R) : (lap C P y j).span<2^b := by
  have h := D.text
  simp only [loopCode,Calls.program,Cmd.span] at h
  unfold lap
  omega

theorem Live.pos (L : Live G orig Z hb y j u B s) (pos : 0<u.state.deficit) :
    s.reg 143≠word b 0 := by
  intro e
  have x := L.ready.live.count
  rw [e,word_val,Nat.zero_mod] at x
  omega

theorem Services.win (D : Services G C hb y j K R) (L : Live G orig Z hb y j u B s)
    (hit : u.Commit z cap es) :
    let left := Stage.Receipt.left (u,cap,es)
    let right := Stage.Receipt.right (u,cap,es)
    ∃ T v ops moves,
      Exec (lap C P y j) s (ops+moves) v ∧
      ((ops+2:ℕ):ℝ) ≤ weight P y j K u (s.reg 141).val ∧
      Replay P finSumFinEquiv finSumFinEquiv Z H 8 B left right T moves ∧
      Live G orig Z hb y j z T v ∧
      (∀ x, quantity x (u.liveEntry (s.reg 141).val).tape +
        z.potential (v.reg 141).val x ≤ u.potential (s.reg 141).val x) ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  intro left right
  have hi := L.ready.position.fit
  have bound := L.ready.position.array
  obtain ⟨packet,space,cursor,price,_⟩ :=
    offer L.ready L.keys (D.job L (by have := hit.same_delta;omega)) hit.1
  obtain ⟨T,v,ops,moves,run,_,lev,replay,_,W,_,_,_,debit,kept⟩ :=
    advance D.input D.bounds D.phase L.ready D.width packet space hit L.keys
      (dark:=(C.paired P).failure P.reserve y j) D.small
  have unchanged (x : Word b) (l : stop Z q H≤x.val) (w : x.val≤P.cell n) :=
    kept x (.inr (.inr ⟨l,w⟩))
  have gap := L.gap
  rw [cursor] at debit
  refine ⟨T,v,ops,moves,run,?_,replay,⟨W,?_,?_,L.keys,gap,?_⟩,debit,
    fun x h => kept x (.inl h)⟩
  · exact (Nat.cast_le (α:=ℝ) |>.mpr (Nat.add_le_add_right lev 2)).trans price
  · exact data_keep L.data (W.position.low W.packed) (fun x h => kept x (.inl h))
  · exact L.pins.move (fun x l w => unchanged x (by omega) w) (by omega)
  · exact G.read (G.hit L.directory hit) (fun x l w => unchanged x l (by omega))

end WMI.PivotCache.Rebase.Register
