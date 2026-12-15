import WMI.GXCompactPanels

/-! # The compact labels select exactly the emitted exchange rows -/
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

namespace Columns

def Images (P : Engines e η g h) (u : Stage c E E) (s : State b) (n : ℕ) : Prop :=
  ∀ nd (S : Physical.Space u.q.labels.length r b),
    Form.Panels (u.book nd S) q (space P r n) (Packed.Image.codec e) s

theorem panels (U : u.q.labels = List.ofFn σ.symm)
    (hb : 0<b)
    (left : Compact.Full e t ((plan P r n b).support false) r (n+r) hb
      (fun i j => coeff σ u false j i))
    (right : Compact.Full e t ((plan P r n b).support true) (n+r) r hb
      (coeff σ u true)) : Images P u t n := by
  have len : u.q.labels.length=n+r := by rw [U,List.length_ofFn]
  intro nd S
  let G := u.book nd S
  have eq : Form.rack G q (space P r n) = plan P r n b := by
    change Rack.Layout.mk u.q.labels.length r b q (space P r n) = _
    rw [len];rfl
  have pos (j : ℕ) (hj : j < u.q.labels.length) :
      σ.symm (⟨j,by omega⟩ : Fin (n+r))=u.q.labels[j] := by
    have ht : (List.ofFn σ.symm)[j]?=some u.q.labels[j] := by
      rw [←U];exact List.getElem?_eq_getElem hj
    rw [List.getElem?_eq_getElem (by simpa [U] using hj),List.getElem_ofFn,Option.some.injEq] at ht
    exact ht
  refine ⟨fun v => (e v).isLt,?_,?_⟩
  · intro i j hj
    have got := left i ⟨j,by change j < u.q.labels.length at hj;omega⟩
    change Enc _ _ _ _ (u.q.v₀.grid i (σ.symm _)) at got
    rw [pos j hj] at got
    rw [eq];exact got
  · intro i hi j
    have got := right ⟨i,by change i < u.q.labels.length at hi;omega⟩ j
    change Enc _ _ _ _ (u.q.v₁.grid j (σ.symm _)) at got
    rw [pos i hi] at got
    rw [eq];exact got

theorem activate (R : Safe P Z b H) (C : Pins P r n H s) (I : Present P Z B s H hb)
    (empty : B.Empty) (O : Twin.Aligned π σ σ B u) (stamp : u.q.labels = List.ofFn σ.symm) :
    ∃ t k, Exec (Export.main q) s k t ∧ k ≤ leftTicks q r n H+rightTicks q r n H ∧
      Frame P r n false s t ∧ Images P u t n ∧ Preserve s t := by
  obtain ⟨v,k,run,fee,fr,L⟩ := leftBank R C I empty O
  have pass : Rank.check scratch (left q)=true := by
    have ok := main_ok q
    rw [Export.main,Rank.check,Bool.and_eq_true] at ok
    exact ok.1
  have cv := C.keep run pass
  have low : stop Z q H ≤ (plan P r n b).support false :=
    R.place.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (R.before false)))
  have iv : Present P Z B v H hb := keep_below I (fun _ hj => fr _ (.inl (hj.trans_le low)))
  obtain ⟨t,go,ft,Y⟩ := rightBank R cv iv empty O
  have ex := Exec.seq run go
  obtain ⟨b₁,b₂⟩:=R.both
  obtain ⟨z₁,z₂,z₃⟩:=R.capacity
  have hh:=R.roomy
  refine ⟨_,_,ex,Nat.add_le_add_right fee _,fun w hw => (ft _ (by omega)).trans (fr _ hw),?_,protect ex (main_ok q)⟩
  exact panels stamp R.basic.2.2.2 (L.keep (by omega) (fun j _ h => ft _ (.inl (by omega)))) Y


end Columns

end WMI.PivotCache.Rebase.Register.Generic
