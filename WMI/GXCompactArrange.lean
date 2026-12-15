import WMI.GXCompactRank

/-! # Physical compact reordering on the actual native state -/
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

def Ordered (z : Stage c E E) (ord : Shift r n) (_ : Twin.Book F r n) (_ : State b) :=
  ∀ x, SortedStep.order z.p x (ord x)

variable [DecidableEq E] [DecidableEq F] [Fintype E]


theorem arrange (M : Stamp σ ℓ u) (step : u.Restart z cap es)
    (hi : ptr (SortedStep.slot P+3) n<2^b) (text : (Cold.code q g h 8).span<2^b) :
    Arrange P hb₀ π σ perm z B (rearrange P) (arrangeCost P r n) (Ordered z) := by
  intro s U
  have hL : 2^0≤n+2 := by omega
  have S := M.dark step
  have time : z.q.top=2*Seed.cols r n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,_⟩ := step
    rw [top,M.length];unfold Seed.cols;omega
  obtain ⟨v,ord,sort,I,fw,ordered,L,D,fr⟩ := rankBoth U S time hi
  have lo := (Nat.le_add_right _ _).trans (PlaceFixed.stops_before_spill P I.room.old hL perm)
  obtain ⟨w,k,go,bill,J,keep⟩ := SortedStep.fixed I U.empty hL lo hi L D fw
  obtain ⟨t,l,done,_,fee,T,_,same,_⟩ :=
    Cold.exec J U.empty (PlaceFixed.key_slot P ord) text
  have scan : SlotsInit.stop r n ≤ ((VBank.Z P r n 0 ord).data false).scan :=
    (J.room.old.low false).trans (J.room.prior false)
  have seal₀ := VBank.axes_top I.room hL
  have seal₁ := VBank.axes_top J.room hL
  have gap := VBank.top_cell P I.room.old
  have large := SortedStep.headroom P n
  have sc : SlotsInit.stop r n≤VBank.top P n := I.room.slots_low.trans seal₀
  have low : Seed.limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
  have bound := tape_low r n
  have keep' (a : Word b) (h : a.val<SlotsInit.stop r n ∨
      (VBank.top P n≤a.val ∧ a.val≤P.cell n+4)) : t.mem a=s.mem a := by
    refine (same _ ?_).trans ((keep _ ?_).trans (fr _ (by omega)))
    · rcases h with h|h
      · exact .inl (h.trans_le scan)
      · exact .inr (seal₁.trans h.1)
    · rcases h with h|h
      · exact .inl h
      · exact .inr ⟨seal₀.trans h.1,by omega⟩
  have fit := SortedStep.wide P n (I.room.old.pos.trans_le I.room.old.rank) hi
  have keys : Edit.Initial z t (keybase r n) (fun _ => false) := by
    apply Emit.Old.keep U.keys
    · rw [List.length_map,Physical.Book.Link.size,S.length];omega
    intro x _ hx
    rw [List.length_map,Physical.Book.Link.size,S.length] at hx
    exact keep' x (.inl (by omega))
  refine ⟨ord,B,t,_,.seq sort (.seq go done),?_,T,U.empty,U.aligned,?_,keys,?_,ordered⟩
  · exact_mod_cast (show 2*SortedStep.price r n (SortedStep.slot P)+2+(k+l)≤arrangeCost P r n by
      unfold arrangeCost;omega)
  · intro x hx
    apply keep'
    unfold VBank.top PlaceFixed.slabBase at *
    omega
  · exact keep' _ (.inr (by rw [word_exact (by omega)];omega))

end WMI.PivotCache.Rebase.Register.Generic
