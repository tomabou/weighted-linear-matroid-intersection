import WMI.SearchBandRead

/-!
# A padded active mask, without touching the permanent slot masks
-/
namespace WMI.Search.Build.Band.Machine
open WMI.RAM WMI.Packed WMI.Search.Nested WMI.Search.Nested.Dispatch WMI.PivotCache WMI.PivotCache.Seed
open WMI.Cost.WideOuter.Reduced
variable {b p q d h a k l n r g u v w i j : ℕ} {s t : State b}
variable {X : Fin n → Fin w} {Y : Fin n ≃ Fin n}
variable {r₀ r₁ r₂ r₃ : Reg}

theorem Wrote.seq {o : State b} (fr : Wrote a d s t) (next : Wrote d h t o)
    (lo : a≤d) (hi : d≤h) : Wrote a h s o :=
  ⟨fun z ok => (next.pins z ok).trans (fr.pins z ok),
   fun z hz => (next.mem z (by omega)).trans (fr.mem z (by omega))⟩

theorem Wrote.zone (fr : Wrote a d s t) : Zone Trials.shield a d s t :=
  ⟨fr.mem,fun z _ h => fr.pins _ (keep_shield z h)⟩

theorem Wrote.low (fr : Wrote a d s t) (fit : a≤2^b) (j : ℕ) (hj : j<a) :
    t.mem (word b j)=s.mem (word b j) := fr.mem _ (.inl (by rw [word_exact (by omega)];exact hj))

def pad := Cmd.seq Clear.code WMI.PivotCache.Gather.line

theorem mask (clear : Clear.Args s d r)
    (copy : WMI.PivotCache.Gather.Cursor s a (d+r) n)
    (lo : a+n≤d) (fit : d+r+n<2^b) :
    ∃ t, Exec pad s (2+5*r+7*n) t ∧
      (∀ j<r, t.mem (word b (d+j))=word b 0) ∧
      (∀ j<n, t.mem (word b (d+r+j))=s.mem (word b (a+j))) ∧
      Wrote d (d+r+n) s t := by
  obtain ⟨x,go,fr,zr⟩ := Clear.exec clear (by omega) (by omega)
  have save (i : Reg) (hi : keep i ∨ (153 < i.val)) : x.reg i=s.reg i := by
    apply Rows.saved go
    have ne (y : Reg) (lo : 150≤y.val) (hi' : y.val≤153) : i≠y := by
      unfold keep at hi;intro e;subst i;omega
    simp [Clear.code,Clear.body,block,Rows.saves,Rows.silent,ne 150 (by decide) (by decide),
      ne 151 (by decide) (by decide)]
  have cursor : WMI.PivotCache.Gather.Cursor x a (d+r) n := by
    obtain ⟨src,dst,one,left⟩ := copy
    exact ⟨(save _ (.inr (by decide))).trans src,(save _ (.inr (by decide))).trans dst,
      (save _ (.inr (by decide))).trans one,(save _ (.inr (by decide))).trans left⟩
  obtain ⟨t,run,read,next⟩ := WMI.PivotCache.Gather.line_exec cursor
    (by omega) (by omega) (by omega) (.inl (by omega))
  rw [show 2+5*r+7*n=1+5*r+(1+7*n) by omega]
  refine ⟨t,.seq go run,?_,?_,?_,?_⟩
  · intro j hj
    rw [next _ (.inl (by rw [word_exact (by omega)];omega)),zr _ hj]
  · intro j hj
    rw [read _ hj,fr _ (.inl (by rw [word_exact (by omega)];omega))]
  · intro z hz
    exact (Rows.saved run z (IndexCopy.copy_cell_saves _ (by unfold keep at hz;omega))).trans
      (save _ (.inl hz))
  · intro z hz
    exact (next z (by omega)).trans (fr z (by omega))

end WMI.Search.Build.Band.Machine
