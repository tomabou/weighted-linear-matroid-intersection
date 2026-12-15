import WMI.GXSelectGrid

/-! # Exact packed gather and free-slot matrix semantics -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Select
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w f p : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

theorem matrix (e : F ≃ Fin q) (ids : Fin n → Fin m)
    (A : Args s f p x (Rows.stride r q (2^H)) d n)
    (R : Room b f p x (Rows.stride r q (2^H)) d n m)
    (I : Input s f p n m ids) (X : Fin r → Fin m → F) (hb : 2^H≤b)
    (resident : ∀ i j,
      Enc (Image.codec e) s (word b (x+(i : Fin m).val*Rows.stride r q (2^H)+
        ((j : Fin r).val/(2^H))*q))
        ⟨j.val%(2^H),(Nat.mod_lt _ (Nat.two_pow_pos H)).trans_le hb⟩ (X j i)) :
    ∃ t, Exec grid s (ticks n (Rows.stride r q (2^H))) t ∧
      Gather.Outside s t d (n*Rows.stride r q (2^H)) ∧
      Planes.FieldImage e t d H n r hb (fun i j => X j (ids i)) := by
  obtain ⟨t,run,fr,got⟩ := grid_exec ids A R I
  refine ⟨t,run,fr,?_⟩
  intro i j a
  have h := resident (ids i) j a
  have copy := got i _ (Compact.low (Nat.two_pow_pos H) j.isLt (e a).isLt)
  unfold hit slot Image.codec at h ⊢
  dsimp only at h ⊢
  unfold Rect.slot Planes.Z
  rw [wAdd] at h ⊢
  rw [Nat.add_mul,Nat.mul_assoc i.val,←Nat.add_assoc,Nat.add_assoc _ (j.val/2^H*q)]
  unfold Rows.stride at copy
  rw [copy,←Nat.add_assoc]
  exact h

end WMI.GX.Net.Physical.Book.Link.Build.Select
