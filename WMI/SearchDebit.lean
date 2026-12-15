import WMI.SearchCharge

/-!
# Actual per-epoch debit on both sides of a successful augmentation

The same cursor discharges both inventories. It advances beyond the
winning root and every earlier return. Any surviving ordinary unspent
target occupied exactly that slot, with the same label, before the
search, and no entry charged its mate.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut Augment
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {a b : Stage c F₀ F₁} {cap lo : ℕ} {es : List Event}

theorem Commit.cursor (h : a.Commit b cap es) (hr : 0 < r) (cur : a.q.Cursor lo) :
    ∃ i z : Fin r, lo ≤ i.val ∧ a.state.b₀ i = .inr z ∧
      Event.ret (.source false (a.p.tag (.inr z))) ∉ es ∧
      b.q.Cursor (i.val+1) := by
  obtain ⟨ps,i,z,parsed,hi,head,removed⟩ := h.seed hr
  have run := a.exact.mp h.1
  obtain ⟨_,play⟩ := a.q.winning_play hr run h.2.1 parsed
  have noRet := play.live .nil (List.mem_reverse.mp (List.mem_of_mem_head? head))
  refine ⟨i,z,?_,hi,noRet,?_⟩
  · by_contra! lt
    apply noRet
    rw [(a.live_total hr cur h.1).2.2]
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,a.q.past_iff.mpr ⟨i,z,lt,hi,rfl⟩,?_⟩
    simp [Frozen.darkTriple,forgot]
  · intro j k lt hj
    have ne : j ≠ i := by rintro rfl; exact removed _ hj
    have hlt : j.val < i.val := by omega
    exact h.dark hr hj (.inr (a.q.earlier_winner hr run h.2.1 parsed hi head (h.survive hj) hlt))

theorem Commit.remaining (h : a.Commit b cap es) (hr : 0 < r)
    {i z : Fin r} (le : lo ≤ i.val) (hi : a.state.b₀ i = .inr z)
    (fresh : Event.ret (.source false (a.p.tag (.inr z))) ∉ es)
    {g : ℕ} {side : Bool} (hw : g ∈ b.wallet (i.val+1) side) :
    g ∈ a.wallet lo side ∧ Event.enter side g ∉ es := by
  rw [b.wallet_iff] at hw
  rw [a.wallet_iff]
  cases side
  · rcases hw with ⟨j,k,lt,hj,rfl⟩|⟨e,hm,rfl,hh⟩
    · rw [h.same_tags]
      refine ⟨.inl ⟨j,k,by omega,h.survive hj,rfl⟩,?_⟩
      exact fun he => fresh (a.q.earlier hr (a.exact.mp h.1) (h.survive hj) he hi lt)
    · obtain ⟨j,hj⟩ := (contains_equiv b.state.aligned e).mp hm
      rw [←b.q.grid.right] at hj
      obtain ⟨ha,hfree,habs⟩ := h.right_slot hr hj hh
      rw [a.q.grid.right] at ha
      rw [h.same_tags]
      exact ⟨.inr ⟨e,matched_right ha,rfl,hfree⟩,habs⟩
  · obtain ⟨e,hm,rfl,hh⟩ := hw
    obtain ⟨x,hx⟩ := b.q.v₀.labels.surjective (.inl e)
    cases x with
    | inl j => exact False.elim (hm ⟨j,by rw [←b.q.grid.left]; exact hx⟩)
    | inr j =>
      obtain ⟨ha,hfree,habs⟩ := h.left_slot hr (j:=j) hx hh
      rw [h.same_tags]
      exact ⟨⟨e,left_free a.q.grid.left ha,rfl,hfree⟩,habs⟩

theorem Commit.debit (h : a.Commit b cap es) (hr : 0 < r) (cur : a.q.Cursor lo) :
    ∃ j : ℕ, lo < j ∧ j ≤ r ∧ b.q.Cursor j ∧ ∀ side : Bool,
      quantity side (a.liveEntry lo).tape + b.potential j side ≤ a.potential lo side := by
  obtain ⟨i,z,le,hi,fresh,next⟩ := h.cursor hr cur
  refine ⟨i.val+1,by omega,i.isLt,next,?_⟩
  intro side
  have keep : b.wallet (i.val+1) side ⊆ a.wallet lo side :=
    fun _ hw => (h.remaining hr le hi fresh hw).1
  have disj : Disjoint (a.claims lo side).toFinset (b.wallet (i.val+1) side) := by
    refine Finset.disjoint_left.mpr ?_
    intro g hc hw
    exact (h.remaining hr le hi fresh hw).2 (a.claim_enter hr cur h.1 (List.mem_toFinset.mp hc))
  rw [←a.claim_length,← List.toFinset_card_of_nodup (a.claim_nodup hr cur side),
    potential,potential,← Finset.card_union_of_disjoint disj]
  exact Finset.card_le_card (Finset.union_subset (a.claim_wallet hr cur side) keep)

end WMI.GX.Net.Priority.Stage
