import WMI.PivotAxisWarm
import WMI.PivotRegisterOuter

/-! # Recovering the live permutation, labels and numerical planes across Reset

The returned state protects only words above the scalar slot tables.
Its two dimensions are recovered separately from Reset's low frame.
-/
namespace WMI.PivotCache.Rebase.Register.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n g h d i k y H Q : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d i}


open WMI.PivotCache.TwinDual (bankTop bankEnd)
set_option maxHeartbeats 1000000


open WMI.PivotCache.TwinDual

theorem high_limit (r n : ℕ) : high r n (limit r n) := by
  unfold high Seed.limit Seed.second Seed.first;omega

theorem recover {Z : TwinDual.Layout r n} (M : Cold.Primal P Z B s H hb)
    (rows : t.mem (word b 0)=word b r) (cols : Header t n)
    (fr : ∀ a : Word b, high r n a.val → t.mem a=s.mem a) :
    Cold.Primal P Z B t H hb := by
  let R := M.room
  have fit : (Z.data false).scan≤2^b := (R.scanOrder false).trans ((R.revStop false).trans R.fit)
  have keysFit : Z.keys+4≤(Z.data false).scan := R.keyhigh.trans (R.prior false)
  have h₀ := high_limit r n
  have h₁ : limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  unfold high at h₀ fr
  refine ⟨R,rows,cols,?_,?_⟩
  · intro y
    have lo := R.keylow
    have a₀ : Z.keys+(if y then 2 else 0)<(Z.data false).scan := by cases y <;> simp <;> omega
    have a₁ : Z.keys+(if y then 2 else 0)+1<(Z.data false).scan := by cases y <;> simp <;> omega
    exact ⟨(fr _ (by rw [word_exact (a₀.trans_le fit)];omega)).trans (M.keys y).1,
      (fr _ (by rw [word_exact (a₁.trans_le fit)];omega)).trans (M.keys y).2⟩
  · intro y
    have prior := R.prior false
    have mh := (R.metaHi y).trans prior
    have ml := R.metaLow y
    have ref := M.one y
    have l : SlotsInit.stop r n≤ptr (side g h y) n := R.old.low y
    exact ⟨ref.packed.frame (fun a z _=>fr a (h₀.trans (h₁.trans (l.trans z)))),
      tag_frame ref.labels (fun a z _=>fr a (h₀.trans ((SlotsInit.bounds y r n).1.trans z))),
      ref.pos.frame (fun a z _=>fr a (h₀.trans (h₁.trans ((R.mapLow y).trans z)))),
      ref.append.keep (fun a z _=>fr a (by omega)) (by omega),
      ref.refresh.keep (mh.trans fit) (fun a z _=>fr a (by omega)),ref.eval⟩

theorem unpermute {N : ℕ} (X : Cache F r N) (C : X.history.length=0) :
    CrossBlock.permute (Equiv.refl _) X=X := by
  cases X with
  | mk base history =>
    cases history with
    | nil => rfl
    | cons => simp at C

theorem base_of_primal (M : Cold.Primal P (coords P r n H) B s H hb) (empty : B.Empty) :
    Base P B s hb := by
  refine ⟨M.room,M.rows,M.cols,?_,fun x=>(M.one x).labels,fun x=>(M.one x).eval⟩
  intro x
  rw [←unpermute (B.cache x) (empty x)]
  exact (M.one x).packed

end WMI.PivotCache.Rebase.Register.Packet
