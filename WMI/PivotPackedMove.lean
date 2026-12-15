import WMI.PivotPackedPrep
import WMI.PivotPackedCommit
import WMI.PivotURefine

/-! # One complete fast packed weighted GX pivot
Read the permanent tag, swap the two slot maps, form the new V row
directly in q-plane packets, then write U and activate both additions.
Both correctness and the tick count apply to the same compiled command.
-/
namespace WMI.PivotCache.PackedMove
open WMI.RAM WMI.Packed WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n L raw fwd inv : ℕ}
  {s t : State b} {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b}
  {C : Cache F r (r+n)} {i : Fin r} {j : Fin n}
  {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r}

def code (e : F ≃ Fin q) : Cmd := .seq (PackedPrep.code e) (URefine.commit e)

def ticks (q r k total L enter : ℕ) :=
  PackedPrep.ticks q k total L enter+(URefine.ticks q r k+2)

def Saved (s t : State b) : Prop :=
  ∀ w : Reg, PackedPrep.Keep w → URefine.Saved w →
    w ≠ 85 → w ≠ 200 → w ≠ 201 → t.reg w=s.reg w

theorem exec (H : Mirror.Ready e C s hL hb raw)
    (hk : C.history.length < Cost.blockSize r) (A : Labels.Args s fwd inv i j)
    (P : Labels.Image s fwd inv z.labels) (hsep : inv+(r+n)≤raw)
    (cols : s.reg 251=word b (r+n)) (lanes : s.reg 252=word b L)
    (eval : C.eval = z.A) :
    ∃ t, Exec (code e) s (ticks q r C.history.length (r+n) L (z.free j).val) t ∧
      Mirror.Ready e (C.push (C.prepare i (z.free j))) t hL hb raw ∧
      Labels.Image t fwd inv (z.swap i j).labels ∧
      (C.push (C.prepare i (z.free j))).eval = (z.swap i j).A ∧
      (C.push (C.prepare i (z.free j))).history.length ≤ Cost.blockSize r ∧
      PackedPrep.External s t fwd inv raw (Start.offset (Mirror.head raw r) q r (r+n) L) r n ∧
      Saved s t := by
  have hkr := PackedCommit.count_le hk
  obtain ⟨v,he,H',P',hQ,hR,hV,hF⟩ := PackedPrep.exec H hkr A P hsep cols lanes
  have hleave : v.reg 103=word b i.val := by
    rw [Rows.saved he _ (PackedPrep.saves _ (by unfold PackedPrep.Keep PackedPrep.geomReg; decide))]
    exact A.leaving
  obtain ⟨t,hU,ht,fru,hs⟩ := URefine.step H' hleave hQ hR hkr hV
  have hcover (a : Word b) (ha : a.val < raw ∨
      Start.offset (Mirror.head raw r) q r (r+n) L ≤ a.val) : t.mem a=v.mem a := by
    exact URefine.outside_regions fru hkr a (ha.imp id Or.inr)
  refine ⟨t,.seq he hU,ht,PackedPrep.labels_keep P' hsep (fun a ha => hcover a (Or.inl ha)),
    ?_,?_,fun a h₁ h₂ => (hcover a h₂).trans (hF a h₁ h₂), ?_⟩
  · rw [C.push_eval,eval]
    rfl
  · simpa [Cache.push] using hk
  · intro w hw hW h₈₅ h₂₀₀ h₂₀₁
    exact (hs w hW h₂₀₀ h₂₀₁ h₈₅).trans (Rows.saved he _ (PackedPrep.saves w hw))

omit [Field F] in
theorem charged (hL : 0<L) (hr : 0<r) (henter : (z.free j).val<r+n) :
    ticks q r C.history.length (r+n) L (z.free j).val+1 ≤
      (200+43*q+24*q*q)*(r+Rows.parts (r+n) L)*(C.history.length+1) := by
  have hc := PackedCommit.charged q C.history.length r (r+n) L (z.free j).val hL henter hr
  unfold ticks PackedPrep.ticks URefine.ticks
  omega

theorem compiled (H : Mirror.Ready e C s hL hb raw)
    (hk : C.history.length < Cost.blockSize r) (A : Labels.Args s fwd inv i j)
    (P : Labels.Image s fwd inv z.labels) (hsep : inv+(r+n)≤raw)
    (cols : s.reg 251=word b (r+n)) (lanes : s.reg 252=word b L)
    (eval : C.eval = z.A) (text : (code e).span < 2^b)
    {D : Matrix (Fin r) (Fin (r+n)) F} (hd : z.Represents D) (hnz : z.grid i j ≠ 0) :
    ∃ t fuel, Exec (code e) s (fuel-1) t ∧ RAM.run (compile (code e)) fuel (word b 0) s=some t ∧
      fuel ≤ (200+43*q+24*q*q)*(r+Rows.parts (r+n) L)*(C.history.length+1) ∧
      Mirror.Ready e (C.push (C.prepare i (z.free j))) t hL hb raw ∧
      Labels.Image t fwd inv (z.swap i j).labels ∧
      (C.push (C.prepare i (z.free j))).eval = (z.swap i j).A ∧
      (C.push (C.prepare i (z.free j))).history.length ≤ Cost.blockSize r ∧
      PackedPrep.External s t fwd inv raw (Start.offset (Mirror.head raw r) q r (r+n) L) r n ∧
      Saved s t ∧
      (z.swap i j).Represents D ∧
      (z.swap i j).grid = WMI.GX.slotPivot false z.grid i j ∧
      (z.swap i j).grid.transpose = WMI.GX.slotPivot true z.grid.transpose j i := by
  obtain ⟨t,he,hM,hP,hEval,hk',hf,hs⟩ := exec H hk A P hsep cols lanes eval
  let n := ticks q r C.history.length (r+n) L (z.free j).val
  exact ⟨t,n+1,by simpa [n] using he,he.run_compile text,
    charged (C:=C) hL (Nat.zero_lt_of_lt i.isLt) (z.free j).isLt,
    hM,hP,hEval,hk',hf,hs,hd.swap hnz⟩

end WMI.PivotCache.PackedMove

