import WMI.GXRankCode

/-!
# Rank-code adapter and frame for the distance image

Save the cursor and count before extraction changes them.  This
adapter is unconditional; the only additional input is the address
of the rank workspace in register 242.
-/
namespace WMI.GX.Net.Physical.Book.Link
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p a n D top Δ : ℕ} {g : Book E K r b} {s t : State b}
variable {vs : List (V E r)} {es : List Adjust.Entry}

def backup : List Op := [.mov 240 230,.mov 241 231]
def restore : List Op := [.mov 230 240,.mov 231 241]
def adjustRank := Cmd.seq (block backup) (.seq program (.seq Rank.program (block restore)))

theorem backup_controls (s : State b) : WMI.PivotCache.Bank.Controls s (execute backup s) := by
  intro j hj
  apply Rank.frame (block_exec _ _) (f:=fun d => decide (239 < d.val)) (by decide)
  simp only [WMI.PivotCache.Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem restore_controls (s : State b) : WMI.PivotCache.Bank.Controls s (execute restore s) := by
  intro j hj
  apply Rank.frame (block_exec _ _) (f:=fun d => decide (229 < d.val)) (by decide)
  simp only [WMI.PivotCache.Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem rank_controls (h : ∀ j, Rank.Active j → t.reg j = s.reg j) :
    WMI.PivotCache.Bank.Controls s t := by
  intro j hj
  apply h
  simp only [WMI.PivotCache.Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Rank.Active <;> decide

variable [DecidableEq E]

theorem image_between {d : V E r → ℕ} (hi : Mate.Image g.directory s d)
    (fr : ∀ x : Word b, g.space.base ≤ x.val → x.val < g.limit → t.mem x = s.mem x) :
    Mate.Image g.directory t d := by
  intro v
  have h := hi v
  have fit := g.directory.fits v
  have hl := distance_low g v
  have hh : g.directory.addr v + planes r ≤ g.limit :=
    ((g.space.inside _ (g.valid v)).2.trans (g.frame_hi _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  refine ⟨h.1,?_⟩
  intro j hj
  rw [fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
  exact h.2 j hj

variable [Field K] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r}

theorem Keys.backup_ready (h : Keys g q X Y s p a top vs es) :
    Keys g q X Y (execute backup s) p a top vs es := by
  let t := execute backup s
  have hp := h.header.ports
  have ports : Select.Header g t := by
    refine ⟨hp.big,hp.stride,?_,?_,?_,hp.width,hp.bits,hp.time⟩
    · rintro ⟨i,j⟩;cases i <;> cases j <;> exact hp.data _
    · rintro ⟨i,j⟩;cases i <;> cases j <;> exact hp.start _
    · rintro ⟨i,j⟩;cases i <;> cases j <;> exact hp.count _
  have deck : Dispatch.Deck g q X Y t := by
    have he (i j) : Dispatch.addr t i j = Dispatch.addr s i j := by
      rcases i with ⟨i,j⟩;cases i <;> cases j <;> rfl
    refine ⟨?_,fun i j hj => ?_,?_⟩
    · rintro ⟨i,j⟩;cases i <;> cases j <;> exact h.deck.output _
    · rw [he];exact h.deck.low _ _ hj
    · intro i j v hv
      have hj : j < (g.group i).length := by
        by_contra! hn;rw [List.getElem?_eq_none hn] at hv;contradiction
      rw [he]
      exact (h.deck.cards _ _ _ hv).keep (Still.of_mem rfl) (h.deck.low _ _ hj)
  exact ⟨⟨⟨h.header.fits,ports,h.header.rank,h.header.size⟩,deck,h.bound,h.coords,h.size,
    h.layout,h.slots.agree rfl,h.cover⟩,h.high,h.keys,h.gap,h.space,h.len,h.old⟩

variable [DecidableEq K] [Fintype E]

theorem program_saved (net : Desc.Network g q X Y Δ) (h : Keys g q X Y s p a top vs es)
    (e : Exec program s n t) (j : Reg) (hj : 239 < j.val) : t.reg j = s.reg j := by
  obtain ⟨u,eu,prep,_,_,_,rk⟩ := launch h.toStart
  obtain ⟨k,w,ew,_,_,_,reg,_⟩ := Dispatch.clocked net prep
  cases e with
  | seq left right =>
    have full : Exec search s _ w := .seq eu ew
    cases end_unique full left
    have ef := Rank.frame right (f:=fun d => decide (d.val < 240)) (by decide)
      j (by simp only [decide_eq_false_iff_not];omega)
    exact ef.trans ((reg _ (by omega)).trans (rk _ (by omega)))

end WMI.GX.Net.Physical.Book.Link
