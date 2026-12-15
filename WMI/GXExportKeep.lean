import WMI.GXExportMain

/-! # Low memory, headers and commit evidence survive export -/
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

theorem Frame.small (fr : Frame P r n false s t) (R : Safe P Z b H)
    (x : Word b) (hx : x.val < space P r n) : t.mem x=s.mem x :=
  fr _ (.inl (hx.trans_le (R.before false)))

theorem Preserve.controls (v : Preserve s t) : Controls s t :=
  fun j hj => v j (.inl hj)

theorem Frame.keep (fr : Frame P r n false s t) (R : Safe P Z b H)
    (J : Jumped P Z H hb u z es B s) (v : Preserve s t) :
    Jumped P Z H hb u z es B t := by
  obtain ⟨f,A⟩ := J.base
  have old : stop Z q H ≤ space P r n :=
    R.place.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have seed : Seed.limit r n ≤ space P r n :=
    (Nat.le_add_right _ _).trans (J.packed.room.slots_low.trans old)
  have low := tape_low r n
  have fit := A.limit
  have read := fr.small R
  have h : P.cell n+4 < space P r n := by unfold space;omega
  have atOld : t.mem (word b (P.cell n+4))=word b u.state.deficit :=
    (read _ (by rw [word_exact (h.trans fit)];exact h)).trans J.old
  have atDigit : Twin.Spill.Parked t P.reserve n (word b i) := by
    change t.mem (word b (P.cell n))=_
    exact (read _ (by rw [word_exact (by omega)];omega)).trans J.digit
  have I := keep_below (t:=t) J.packed (fun _ hj => read _ (hj.trans_le old))
  have data := data_keep (t:=t) J.data (seed.trans_lt fit) (fun _ hj => read _ (by omega))
  refine ⟨⟨I,J.empty,J.before,J.after,⟨f,A.keep read⟩,data,atDigit,atOld,
    (v _ (.inr (.inr (by decide)))).trans J.top,(v _ (.inr (.inl rfl))).trans J.labels,
    (v _ (.inr (.inr (by decide)))).trans J.prices,
    (v.controls _ (by decide)).trans J.cleared,(v.controls _ (by decide)).trans J.flag⟩,
    (v.controls _ (by decide)).trans J.rows,
    (v _ (.inr (.inr (by decide)))).trans J.scratch,(v _ (.inr (.inr (by decide)))).trans J.left,
    (v _ (.inr (.inr (by decide)))).trans J.right,(v _ (.inr (.inr (by decide)))).trans J.weight⟩


end WMI.PivotCache.Rebase.Register.Export
