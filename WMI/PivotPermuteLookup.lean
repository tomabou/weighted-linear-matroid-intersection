import WMI.PivotCrossPermute

/-! The priority order is fixed for a whole Step. Its physical-to-original
bijection stays read-only as slot labels exchange and rank-one factors are
appended. Lookup translates the selected permanent label to a physical
packet coordinate in two scalar instructions; no permutation is rebuilt. -/
namespace WMI.PivotCache.Position
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b n p : ℕ} {s t : State b} {P : Fin n ≃ Fin n}

structure Image (s : State b) (p : ℕ) (P : Fin n ≃ Fin n) : Prop where
  fit : p+n ≤ 2^b
  inverse : ∀ x : Fin n, s.mem (word b (p+x.val)) = word b (P.symm x).val

def code : List Op := [.alu .add 94 99 93,.load 93 94]

theorem lookup (H : Image s p P) (table : s.reg 99=word b p) (label : s.reg 93=word b x.val) :
    let t := execute code s
    Exec (block code) s 2 t ∧ t.reg 93=word b (P.symm x).val ∧ t.mem=s.mem := by
  refine ⟨block_exec _ _,?_,rfl⟩
  change s.mem (Bin.eval .add (s.reg 99) (s.reg 93)) = _
  rw [table,label,wAdd]
  exact H.inverse x

theorem saves (z : Reg) (label : z≠93) (scratch : z≠94) :
    Rows.saves z (block code) = true := by simp [code,block,Rows.saves,Rows.silent,label,scratch]

theorem Image.frame (H : Image s p P)
    (fr : ∀ a : Word b, p≤a.val → a.val<p+n → t.mem a=s.mem a) : Image t p P := by
  refine ⟨H.fit,fun x => ?_⟩
  have hx := x.isLt
  rw [fr _ (by rw [word_exact (by have := H.fit;omega)];omega)
    (by rw [word_exact (by have := H.fit;omega)];omega)]
  exact H.inverse x

theorem Image.between (H : Image s p P) {fwd inv raw stop r k : ℕ}
    (lo : inv+(r+k)≤p) (hi : p+n≤raw)
    (fr : ∀ a : Word b, (a.val<fwd ∨ inv+(r+k)≤a.val) →
      (a.val<raw ∨ stop≤a.val) → t.mem a=s.mem a) : Image t p P :=
  H.frame (fun a l h => fr a (.inr (lo.trans l)) (.inl (h.trans_le hi)))

end WMI.PivotCache.Position
