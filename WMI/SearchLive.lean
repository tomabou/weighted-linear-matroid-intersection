import WMI.SearchSkip
import WMI.GXContinue

/-!
# Capped search on the live suffix of slots

Starting at a cursor reads only slots from that position onwards; it
does not test old slots for darkness.  The proof also relates the
actual first-entry costs on each side to the old specification.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut WMI.Search.Recursive
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ : ℕ}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}

namespace Sheet
variable (q : Sheet p s x y Δ F₀ F₁)

/-- A proof invariant, not a test run over the prefix. -/
def Cursor (lo : ℕ) : Prop :=
  ∀ i k : Fin r, i.val < lo → s.b₀ i = .inr k → q.b₀.Dark i

omit [DecidableEq E] [DecidableEq K] in
theorem cursor_zero : q.Cursor 0 := fun _ _ h => False.elim (Nat.not_lt_zero _ h)

def active (lo : ℕ) : List Seed :=
  (List.ofFn (fun i : Fin (r-lo) => (⟨lo+i.val,by omega⟩ : Fin r))).filterMap q.seedAt

theorem active_live (lo : ℕ) : q.active lo = q.live lo := by
  unfold active live
  apply congrArg (List.filterMap q.seedAt)
  apply List.ext_getElem (by simp)
  intro i h h'
  rw [List.getElem_ofFn,List.getElem_drop,List.getElem_finRange]
  rfl

theorem active_bound (lo : ℕ) : (q.active lo).length ≤ r-lo :=
  (List.length_filterMap_le _ _).trans (by simp)

theorem past_distinct (lo : ℕ) :
    ((q.past lo).map (fun a => Stack.forget a.2)).Nodup := by
  rw [past,List.map_filterMap]
  refine List.Nodup.filterMap ?_ ((List.nodup_finRange _).sublist (List.take_sublist _ _))
  intro i j b hi hj
  cases h : s.b₀ i with
  | inl => simp [seedAt,h] at hi
  | inr k =>
    cases h' : s.b₀ j with
    | inl => simp [seedAt,h'] at hj
    | inr k' =>
      simp [seedAt,h,h',forgot] at hi hj
      exact q.slot_unique h h' (Node.source.inj (hi.trans hj.symm)).2

theorem dark_empty (i : Fin r) (hd : q.b₀.Dark i) :
    q.graph.kids (.source false (p.tag (s.b₀ i))) = [] := by
  have he := left_exact q.hp q.ht q.hl q.mask q.cut q.grid.left q.hc₀ i
  dsimp only at he
  change (q.graph.row q.graph.cols false (p.tag (s.b₀ i))).map _ = []
  unfold graph
  rw [← he]
  suffices leftSlots q.hp q.ht q.hl q.mask q.cut q.v₀ q.fs₀ i = [] by rw [this]; rfl
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro j hj
  have hv := List.mem_map_of_mem (f:=fun j => p.tag (q.v₀.free j)) hj
  rw [he] at hv
  obtain ⟨hm,_,e,_,hv,_⟩ := (row_left q.hp q.ht q.hl q.mask q.cut _ _).mp hv
  exact hd j ((left_slot_iff q.hp q.ht q.hl q.mask q.cut q.grid.left q.grid.mat₀
    q.grid.slot₀ q.grid.key₀ q.grid.free₀ q.hc₀ i j (p.inj hv).symm).mp hj).2

def offPast (lo : ℕ) (v : Node) : Prop :=
  ∀ i k : Fin r, i.val < lo → s.b₀ i = .inr k → v ≠ .source false (p.tag (.inr k))

theorem kids_off (lo : ℕ) (v : Node) (w : Node) (hw : w ∈ q.graph.kids v) :
    offPast (s:=s) (p:=p) lo w := by
  intro i k _ hi he
  subst w
  cases v with
  | source => simp [Frozen.kids] at hw
  | target b t =>
    cases b
    · simp [Frozen.kids] at hw
    · by_cases ht : q.graph.mate true t = true
      · simp [Frozen.kids,ht] at hw
        subst t
        exact q.no_mate hi ht
      · simp [Frozen.kids,ht] at hw

theorem live_answer (h : q.Cursor lo) :
    answer (reference q.graph.dag (p.seeds s q.graph) [] []) =
      (q.past lo).flatMap Frozen.darkTriple ++ answer (reference q.graph.dag (q.active lo) [] []) := by
  rw [active_live]
  have hu : q.graph.Unsplit := split_order q.hp q.ht q.hl q.mask q.cut
  have shape (a : Seed) (ha : a ∈ p.seeds s q.graph) : ∃ v, a.2 = q.graph.part v := by
    obtain ⟨v,hv,_⟩ := p.covers_seeds s q.labels q.graph false a ha
    exact ⟨v,hv⟩
  obtain ⟨_,all⟩ := Frozen.reference_sweep hu _ shape [] []
  obtain ⟨_,live⟩ := Frozen.reference_sweep hu (q.live lo)
    (fun a ha => shape a (by rw [q.seed_split lo]; exact List.mem_append_right _ ha)) [] []
  have hx : ∀ l m, q.graph.Roots (p.seeds s q.graph) ([],[]) l m →
      l = (q.past lo).flatMap Frozen.darkTriple ++
        (reference q.graph.dag (q.live lo) [] []).map Tick.event := by
    intro l m tr
    rw [q.seed_split lo] at tr
    refine tr.omit (ok:=offPast (s:=s) (p:=p) lo) live ?_ (q.past_distinct lo) ?_ ?_
      (q.kids_off lo)
    · intro a ha
      obtain ⟨i,k,lt,hi,rfl⟩ := q.past_iff.mp ha
      simp only [forgot]
      exact ⟨_,rfl,by rw [← hi]; exact q.dark_empty i (h i k lt hi)⟩
    · intro a ha
      obtain ⟨i,k,lt,hi,rfl⟩ := q.past_iff.mp ha
      exact fun ho => ho i k lt hi (forgot _ _)
    · intro a ha
      obtain ⟨i,k,le,hi,rfl⟩ := q.live_iff.mp ha
      intro j z lt hj he
      simp only [forgot] at he
      obtain rfl := q.slot_unique hi hj (Node.source.inj he).2
      omega
  rw [← Frozen.trim_ticks,← Frozen.trim_ticks,hx _ _ all,Frozen.dark_trim]

end Sheet

namespace Stage
variable (a : Stage c F₀ F₁)

def liveEntry (lo : ℕ) : WMI.Cost.Entry := ⟨a.q.graph.dag,a.q.active lo,[],[]⟩

def liveDispatch (lo : ℕ) : Option (ℕ × List Event) :=
  let A := atoms a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut
  recursiveDoubling A.upper A.lower r a.q.labels.length a.q.graph.dag (a.q.active lo) [] []

theorem live_quantity (h : a.q.Cursor lo) (i : Bool) :
    quantity i a.entry.tape = (if i then 0 else (a.q.past lo).length) +
      quantity i (a.liveEntry lo).tape := by
  rw [Frozen.quantity_count,Frozen.quantity_count]
  change (answer (reference a.q.graph.dag (a.p.seeds a.state a.q.graph) [] [])).countP _ = _
  rw [a.q.live_answer h,List.countP_append,Frozen.dark_charge]
  rfl

theorem live_total (hr : 0 < r) (h : a.q.Cursor lo) {cap : ℕ} {es : List Event}
    (full : a.dispatch = some (cap,es)) :
    let e := a.liveEntry lo
    a.liveDispatch lo = some (e.accepted r a.q.labels.length,answer e.tape) ∧
    WMI.Cost.LastCap r a.q.labels.length (quantity false e.tape) (quantity true e.tape)
      (e.accepted r a.q.labels.length) ∧
    es = (a.q.past lo).flatMap Frozen.darkTriple ++ answer e.tape := by
  intro e
  have h₀ := a.inventory.1
  have h₁ := a.inventory.2
  rw [a.live_quantity h] at h₀ h₁
  obtain ⟨run,hc,_⟩ := e.result (n:=a.q.labels.length) hr
    ((Nat.le_add_left _ _).trans h₀) ((Nat.le_add_left _ _).trans h₁)
  obtain ⟨_,_,eq,_,ht,_⟩ := a.total hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (full.symm.trans eq))
  exact ⟨by rw [liveDispatch,recursive_doubling_eq]; exact run,hc,ht.trans (a.q.live_answer h)⟩


theorem live_win (hr : 0 < r) (h : a.q.Cursor lo) {cap : ℕ} {es : List Event}
    (full : a.dispatch = some (cap,es)) :
    (∃ e ∈ answer (a.liveEntry lo).tape, cost e = .win) ↔
      ∃ e ∈ es, cost e = .win := by
  rw [(a.live_total hr h full).2.2]
  constructor
  · rintro ⟨e,he,hc⟩
    exact ⟨e,List.mem_append_right _ he,hc⟩
  · rintro ⟨e,he,hc⟩
    rcases List.mem_append.mp he with h'|h'
    · exact False.elim (Frozen.dark_nowin _ ⟨e,h',hc⟩)
    · exact ⟨e,h',hc⟩

end Stage
end WMI.GX.Net.Priority
