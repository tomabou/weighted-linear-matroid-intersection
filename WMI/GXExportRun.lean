import WMI.GXExportMain

/-! # Preserving both exports and the live source records -/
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

theorem run (R : Safe P Z b H) (C : Pins P r n H s) (I : Present P Z B s H hb)
    (empty : B.Empty) (O : Official B u) (stamp : Stamp u) :
    ∃ t k, Exec (main q) s k t ∧ k ≤ leftTicks q r n H+rightTicks q r n H ∧
      Frame P r n false s t ∧ Support P u t ∧ Preserve s t := by
  obtain ⟨v,k,run,fee,fr,L⟩ := emit_left R C I empty O
  have pass : Rank.check scratch (left q)=true := by
    have ok := main_ok q
    rw [main,Rank.check,Bool.and_eq_true] at ok
    exact ok.1
  have cv := C.keep run pass
  have low : stop Z q H ≤ (plan P r n b).support false :=
    R.place.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (R.before false)))
  have iv : Present P Z B v H hb := keep_below I (fun _ hj => fr _ (.inl (hj.trans_le low)))
  obtain ⟨t,go,ft,Y⟩ := emit_right R cv iv empty O
  have ex := Exec.seq run go
  obtain ⟨b₁,b₂⟩:=R.both
  obtain ⟨z₁,z₂,z₃⟩:=R.capacity
  have hh:=R.roomy
  refine ⟨_,_,ex,Nat.add_le_add_right fee _,fun w hw => (ft _ (by omega)).trans (fr _ hw),?_,protect ex (main_ok q)⟩
  exact realign stamp R.basic.2.2.2 (L.keep (by omega) (fun j _ h => ft _ (.inl (by omega)))) Y


end WMI.PivotCache.Rebase.Register.Export
