import WMI.GXRankWidth

/-!
# Decoding the actual normalized signed tape

The final memory assertion mentions the mathematical labels, not
the generic sorting specification. In particular each right price is
stored negated, both edit bits are zero, and both priorities agree
with the *one common* ordering of all tags.
-/
namespace WMI.GX.Net.Physical.Book.Link
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p a D top Δ : ℕ} {g : Book E K r b} {s : State b}
variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r} [DecidableEq K] [Fintype E]
variable {pr : Priority E r} {f : V E r → Bool}

def Current (g : Book E K r b) (q : c.At) (pr : Priority E r) (X Y : Labels E r)
    (f : V E r → Bool) (s : State b) (p a top : ℕ) :=
  let vs := ordered pr g.labels
  Keys g q X Y s p a top vs (vs.map (record pr X Y f (fun _ => 0))) ∧ RankRoom g s vs.length

def Output (pr : Priority E r) (ls : List E) (X Y : Labels E r) (d : V E r → ℕ)
    (s : State b) (a : ℕ) :=
  Adjust.Tape s a ((ordered pr ls).map (record pr X Y (fun _ => false) d))

def Sorted (pr : Priority E r) (ls : List E) (X Y : Labels E r) (d : V E r → ℕ)
    (s : State b) (p : ℕ) :=
  Rank.ByPriority s p ((ordered pr ls).map (record pr X Y (fun _ => false) d))

theorem repriced (net : Desc.Network g q X Y Δ) (input : Current g q pr X Y f s p a top)
    (cut : Emit.Cut q (distances g q X Y) D)
    (bound : ∀ i z, pr.t i (pr.tag z) ≤ top)
    (prio : (D+1)*(top+1) ≤ (Cost.Radix.base (2*(g.labels.length+r)))^8)
    (left : ∀ z, Signed.Fits b (lowerPrice X (fun z => distances g q X Y (false,z)) D z))
    (right : ∀ z, Signed.Fits b (-raisePrice Y (fun z => distances g q X Y (true,z)) D z)) :
    let d := distances g q X Y
    let n := 2*(g.labels.length+r)
    ∃ k t, Exec adjustRank s k t ∧ k ≤ normalCost g q X Y n ∧
      WMI.PivotCache.Bank.Controls s t ∧ NormalFrame g s t a n ∧
      t.reg 230 = word b a ∧ t.reg 231 = word b n ∧ t.reg 242 = word b g.limit ∧
      Output (pr.next g.labels d top D) g.labels
        (lowerPrice X (fun z => d (false,z)) D) (raisePrice Y (fun z => d (true,z)) D) d t a ∧
      Mate.Image g.directory t d ∧
      Sorted (pr.next g.labels d top D) g.labels
        (lowerPrice X (fun z => d (false,z)) D) (raisePrice Y (fun z => d (true,z)) D) d t g.limit := by
  intro d n
  let vs := ordered pr g.labels
  have len : vs.length = n := size _ _
  obtain ⟨h,room⟩ := input
  have actual : Keys g q X Y s p a top vs (vs.map (record pr X Y f d)) :=
    ⟨h.toStart,h.high,h.keys,h.gap,h.space,by rw [List.length_map],same_old _ _ _ h.old⟩
  have ok (e) (he : e ∈ vs.map (record pr X Y f d)) : Adjust.Legal b top D e := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    have := h.bound
    exact legal bound (by omega) (capped g q X Y) left right v
  have eq : vs.map (distances g q X Y) = (vs.map (record pr X Y f d)).map Adjust.Entry.dist := by
    rw [List.map_map];rfl
  obtain ⟨k,t,e,hk,ctrl,fr,ptr,cnt,loc,out,img,sorted⟩ :=
    normalize_run net actual room cut eq ok (by rw [len];exact prio)
  rw [len] at hk fr cnt
  have both : Adjust.Tape t a
      (((vs.map (record pr X Y f d)).map (Adjust.update top D)).map
        (normalize (levels ((vs.map (record pr X Y f d)).map (Adjust.update top D))))) ∧
      Rank.ByPriority t g.limit
      (((vs.map (record pr X Y f d)).map (Adjust.update top D)).map
        (normalize (levels ((vs.map (record pr X Y f d)).map (Adjust.update top D))))) := ⟨out,sorted⟩
  have er : (vs.map (record pr X Y f d)).map (Adjust.update top D) = vs.map (raw pr X Y f d top D) := by
    rw [List.map_map];rfl
  rw [er] at both
  unfold vs at both
  rw [normalized g.cover] at both
  exact ⟨k,t,e,hk,ctrl,fr,ptr,cnt,loc,both.1,img,both.2⟩

end WMI.GX.Net.Physical.Book.Link
