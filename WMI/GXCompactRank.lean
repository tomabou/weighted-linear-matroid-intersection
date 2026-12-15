import WMI.GXCompactReload
import WMI.PivotResidentFixed

/-! # Actual compact rank tapes and physical Step permutations -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.Search.Cut
variable {ℓ N : ℕ} {reorder : Cmd} {Γ K A : ℝ} {hb₀ : 2^0≤b}
set_option maxHeartbeats 2600000


open WMI.PivotCache.TwinDual.Recode

def laneZero : List Op := [.lit 246 0,.lit 247 1]

def sortBoth (P : Engines e η g h) :=
  Cmd.seq (SortedStep.both (SortedStep.slot P)) (block laneZero)

def rearrange (P : Engines e η g h) :=
  Cmd.seq (sortBoth P) (.seq (Place.fixedCode P) (Cold.code q g h 8))

def arrangeCost (P : Engines e η g h) (r n : ℕ) :=
  2*SortedStep.price r n (SortedStep.slot P)+2+
    Place.fixedFee P 0 r n+Cold.fee q r n 0 g h 8

/-- The entire quote includes both physical rank tapes. A tiny
instruction block selects the actual scalar depth at restart; unlike
the full-input path it does not infer a dyadic height from n. -/
theorem rankBoth (U : Repriced P (VBank.Z P r n 0 perm) 0 hb₀ π σ z B s)
    (stamp : Stamp σ ℓ z) (time : z.q.top=2*Seed.cols r n)
    (hi : ptr (SortedStep.slot P+3) n<2^b) :
    ∃ v, ∃ ord : Shift r n, Exec (sortBoth P) s (2*SortedStep.price r n (SortedStep.slot P)+2) v ∧
      Cold.Primal P (VBank.Z P r n 0 perm) B v 0 hb₀ ∧
      (∀ x, Position.Forward v (SortedStep.place (SortedStep.slot P) n x) (ord x)) ∧
      (∀ x, SortedStep.order z.p x (ord x)) ∧
      v.reg 247=word b (2^0) ∧ v.reg 246=word b 0 ∧
      (∀ a : Word b, a.val<ptr (SortedStep.slot P) n → v.mem a=s.mem a) := by
  let Z := VBank.Z P r n 0 perm
  have room := U.packed.room
  have sp := room.old
  have hr := sp.pos
  have hn := sp.rank
  have fit := SortedStep.wide P n (hr.trans_le hn) hi
  have hL : 2^0≤n+2 := by omega
  have gap : stop Z q 0 ≤ P.cell n :=
    (Nat.le_add_right _ _).trans (PlaceFixed.stops_before_spill P sp hL perm)
  have low : Seed.limit r n ≤ P.cell n := (Nat.le_add_right _ _).trans (room.slots_low.trans gap)
  have S := SortedStep.slab P hr hn low fit
  obtain ⟨dist,o,_⟩ := U.order
  have read (x : Bool) : SortedStep.Read z.p n x s := by
    have R := ColumnRank.resident stamp.aligned z.q.hl o π U.aligned.tags
      (fun i j => (z.bound i j).trans_eq time) x
    rw [ColumnRank.ranks_length] at R
    exact R
  obtain ⟨w,ord,T,fw,ord',fr⟩ := SortedStep.twice U.packed.rows U.packed.cols S read
  let v := execute laneZero w
  have same : v.mem=w.mem := rfl
  have keep (a : Word b) (ha : a.val<ptr (SortedStep.slot P) n) :=
    (congrFun same a).trans (fr a (.inl (by omega)))
  have rest : Cold.Primal P Z B v 0 hb₀ :=
    (Cold.Primal.ofPresent U.packed).keep (fun a h => keep a (((h.trans_le
      (room.scanOrder false)).trans_le (room.revStop false)).trans_le
        (gap.trans ((Nat.le_add_right _ _).trans (SortedStep.headroom P n)))))
  exact ⟨v,ord,.seq T (block_exec laneZero w),rest,
    fun x i => (congrFun same _).trans (fw x i),ord',rfl,rfl,keep⟩

end WMI.PivotCache.Rebase.Register.Generic
