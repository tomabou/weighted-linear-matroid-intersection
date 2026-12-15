import WMI.SearchLive

/-!
# Source potential of a live epoch

Charge actual enter events, not every occupied source in the full
graph. An available source is either a singleton at or beyond the
cursor or the mate of an ordinary unspent target. Finite sets here
are accounting devices, not data structures used by the search.
-/
namespace WMI.Search.Cut.Frozen
open WMI.GX.Net.Priority

variable {f : Frozen} {s t : Seen} {m n : Marks} {es : List Event}
variable {i : Bool} {g : ℕ}

def ticket (i : Bool) : Event → Option ℕ
  | .enter j g => if i = j then some g else none
  | _ => none

theorem ticket_iff : g ∈ es.filterMap (ticket i) ↔ Event.enter i g ∈ es := by
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp h
    cases e <;> try cases eq
    case enter j t =>
      simp [ticket] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact he
  · exact fun he => List.mem_filterMap.mpr ⟨_,he,by simp [ticket]⟩

theorem ticket_cost (ts : List Tick) (i : Bool) :
    ((answer ts).filterMap (ticket i)).length = quantity i ts := by
  rw [quantity_count]
  suffices ∀ es : List Event, (es.filterMap (ticket i)).length = es.countP (paid i) from
    this _
  intro es
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [List.filterMap_cons,List.countP_cons,ticket,paid,cost,ih]
    case enter j g =>
      by_cases h : i = j
      · subst j; simp [ih]
      · simp [h,Ne.symm h,ih]

theorem Plays.unseen (h : f.Plays s m es t n) (he : Event.enter i g ∈ es) :
    ¬f.Was m (.source i g) := by
  induction h with
  | nil => cases he
  | cons a _ ih =>
    rcases List.mem_cons.mp he with hh|hh
    · subst_vars; cases a; assumption
    · exact fun hv => ih hh (a.keeps _ hv)

theorem Plays.once_enter (h : f.Plays s m es t n) (i : Bool) :
    (es.filterMap (ticket i)).Nodup := by
  induction h with
  | nil => simp
  | cons a rest ih =>
    cases a <;> try exact ih
    case enter j g _ _ =>
      by_cases he : i = j
      · subst j
        rw [List.filterMap_cons,show ticket i (.enter i g) = some g from by simp [ticket]]
        exact List.nodup_cons.mpr ⟨fun h => rest.unseen (ticket_iff.mp h)
          ((f.was_mark _ _ _).mpr (.inl rfl)),ih⟩
      · simp [ticket,he,ih]

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
variable (a : Stage c F₀ F₁)

/-- Label tags available for a first source entry on a given side. -/
def Eligible (lo : ℕ) : Bool → ℕ → Prop
  | false, g =>
    (∃ i k : Fin r, lo ≤ i.val ∧ a.state.b₀ i = .inr k ∧ a.p.tag (.inr k) = g) ∨
    (∃ e, matched a.state e ∧ a.p.tag (.inl e) = g ∧ a.q.mask true g = false)
  | true, g =>
    ∃ e, ¬matched a.state e ∧ a.p.tag (.inl e) = g ∧ a.q.mask false g = false

def tagPool : Bool → List ℕ
  | false => (List.finRange r).map (fun i => a.p.tag (a.state.b₀ i))
  | true => a.q.labels.map (fun e => a.p.tag (.inl e))

noncomputable def wallet (lo : ℕ) (side : Bool) : Finset ℕ := by
  classical
  exact (a.tagPool side).toFinset.filter (a.Eligible lo side)

noncomputable def potential (lo : ℕ) (side : Bool) := (a.wallet lo side).card

omit [DecidableEq E] [DecidableEq K] in
theorem wallet_iff {side : Bool} {g : ℕ} :
    g ∈ a.wallet lo side ↔ a.Eligible lo side g := by
  classical
  rw [wallet,Finset.mem_filter,List.mem_toFinset]
  refine and_iff_right_of_imp ?_
  intro h
  cases side
  · rcases h with ⟨i,k,_,hi,rfl⟩|⟨e,⟨i,hi⟩,rfl,_⟩ <;>
      exact List.mem_map.mpr ⟨i,by simp,by rw [hi]⟩
  · obtain ⟨e,_,rfl,_⟩ := h
    exact List.mem_map.mpr ⟨e,a.q.hl e,rfl⟩

omit [DecidableEq E] [DecidableEq K] in
theorem potential_bound (lo : ℕ) (side : Bool) :
    a.potential lo side ≤ if side then a.q.labels.length else r := by
  classical
  refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le (a.tagPool side)).trans ?_)
  cases side <;> simp [tagPool]

def claims (lo : ℕ) (side : Bool) :=
  (answer (a.liveEntry lo).tape).filterMap (Frozen.ticket side)

theorem claim_iff {side : Bool} {g : ℕ} :
    g ∈ a.claims lo side ↔ Event.enter side g ∈ answer (a.liveEntry lo).tape :=
  Frozen.ticket_iff

theorem claim_length (lo : ℕ) (side : Bool) :
    (a.claims lo side).length = quantity side (a.liveEntry lo).tape :=
  Frozen.ticket_cost _ _

theorem claim_nodup (hr : 0 < r) (h : a.q.Cursor lo) (side : Bool) :
    (a.claims lo side).Nodup := by
  obtain ⟨_,_,full,_⟩ := a.total hr
  obtain ⟨_,_,play,_⟩ := doubling_play a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr (a.exact.mp full)
  have nd := play.once_enter side
  rw [(a.live_total hr h full).2.2,List.filterMap_append] at nd
  exact nd.of_append_right

theorem claim_fresh (hr : 0 < r) (h : a.q.Cursor lo) {side : Bool} {g : ℕ}
    (hc : g ∈ a.claims lo side) :
    Event.enter side g ∉ (a.q.past lo).flatMap Frozen.darkTriple := by
  obtain ⟨_,_,full,_⟩ := a.total hr
  obtain ⟨_,_,play,_⟩ := doubling_play a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr (a.exact.mp full)
  have nd := play.once_enter side
  rw [(a.live_total hr h full).2.2,List.filterMap_append,List.nodup_append] at nd
  exact fun he => nd.2.2 g (Frozen.ticket_iff.mpr he) g hc rfl

theorem claim_enter (hr : 0 < r) (h : a.q.Cursor lo) {side : Bool} {g : ℕ}
    {cap : ℕ} {es : List Event} (full : a.dispatch = some (cap,es))
    (hc : g ∈ a.claims lo side) : Event.enter side g ∈ es := by
  rw [(a.live_total hr h full).2.2]
  exact List.mem_append_right _ (a.claim_iff.mp hc)

theorem claim_wallet (hr : 0 < r) (h : a.q.Cursor lo) (side : Bool) :
    (a.claims lo side).toFinset ⊆ a.wallet lo side := by
  intro g hc
  rw [List.mem_toFinset] at hc
  rw [a.wallet_iff]
  obtain ⟨_,_,full,_⟩ := a.total hr
  have he := a.claim_enter hr h full hc
  have run := a.exact.mp full
  cases side
  · obtain ⟨i,hg,hx⟩ := left_enters a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr run g he
    rcases hx with ⟨k,hk⟩|⟨⟨e,hm⟩,hu⟩
    · rw [hk] at hg
      refine .inl ⟨i,k,?_,hk,hg⟩
      by_contra! hi
      apply a.claim_fresh hr h hc
      refine List.mem_flatMap.mpr ⟨_,a.q.past_iff.mpr ⟨i,k,hi,hk,rfl⟩,?_⟩
      simp [Frozen.darkTriple,forgot,hg]
    · rw [hm] at hg
      exact .inr ⟨e,⟨i,hm⟩,hg,hu⟩
  · obtain ⟨e,hg,hm,_,hu⟩ := right_enters a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr run g he
    exact ⟨e,hm,hg,hu⟩

theorem live_spend (hr : 0 < r) (h : a.q.Cursor lo) (side : Bool) :
    quantity side (a.liveEntry lo).tape ≤ a.potential lo side := by
  rw [← a.claim_length,← List.toFinset_card_of_nodup (a.claim_nodup hr h side)]
  exact Finset.card_le_card (a.claim_wallet hr h side)

end WMI.GX.Net.Priority.Stage
