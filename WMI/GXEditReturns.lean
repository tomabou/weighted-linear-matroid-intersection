import WMI.GXEditMeaning
import WMI.SearchShift

/-!
# Recovering the unique physical slot from a return

A numerical tag alone would be insufficient if a vertex could occur
as both source and target in the same search. The actual rows and
seed list exclude that situation. This holds also for the shorter
event tape returned by a suffix-only (non-dark) search.
-/
namespace WMI.GX.Net.Physical.Book.Link.Edit
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX.Net.Priority

variable {E K F₀ F₁ : Type} [Field K] {r n b cap lo : ℕ} {es : List Event}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c F₀ F₁} [DecidableEq E]

structure Returns (u : Stage c F₀ F₁) (es : List Event) : Prop where
  image : ∀ v, Event.ret v ∈ es → ∃ z, u.p.node u.state z = v
  once : ∀ v, es.count (.ret v) ≤ 1
  noSingleton : ∀ i j, Event.ret (.target i (u.p.tag (.inr j))) ∉ es

theorem Returns.suffix {xs : List Event} (h : Returns u (xs ++ es)) : Returns u es := by
  refine ⟨fun v hv => h.image _ (List.mem_append_right _ hv),?_,
    fun i j hv => h.noSingleton i j (List.mem_append_right _ hv)⟩
  intro v
  have := h.once v
  rw [List.count_append] at this
  omega

variable [DecidableEq K]
theorem returns (hr : 0 < r) (run : u.dispatch = some (cap,es)) : Returns u es := by
  have pass := u.exact.mp run
  obtain ⟨_,_,play,_⟩ := doubling_play u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut hr pass
  refine ⟨?_,doubling_once u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut hr pass,?_⟩
  · rintro (⟨_|_,g⟩|⟨_|_,g⟩) hv
    · obtain ⟨j,hj,_⟩ := left_enters u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut hr pass g
        ((play.ret_enter hv).resolve_left (by simp))
      exact ⟨(false,u.state.b₀ j),by rw [u.p.basic_left,hj]⟩
    · obtain ⟨e,he,hf,_⟩ := right_enters u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut hr pass g
        ((play.ret_enter hv).resolve_left (by simp))
      exact ⟨(true,.inl e),by simp [Priority.node,he,hf]⟩
    · obtain ⟨a,ha⟩ := (play.ret_target hv).resolve_left (by simp)
      obtain ⟨_,_,e,_,he,hf,_⟩ := (Priority.row_left u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut _ _).mp ha
      exact ⟨(false,.inl e),by simp [Priority.node,he,hf]⟩
    · obtain ⟨a,ha⟩ := (play.ret_target hv).resolve_left (by simp)
      obtain ⟨_,j,_,_,hj,_⟩ := (Priority.row_right u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut _ _).mp ha
      exact ⟨(true,u.state.b₁ j),by rw [u.p.basic_right,hj]⟩
  · rintro (_|_) j
    · exact u.q.no_shadow hr pass j
    · exact doubling_no_terminal_ret u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut hr pass j

theorem live_returns (hr : 0 < r) (run : u.dispatch = some (cap,es)) (cur : u.q.Cursor lo) :
    Returns u (answer (u.liveEntry lo).tape) := by
  have h := returns hr run
  obtain ⟨_,_,eq⟩ := u.live_total hr cur run
  rw [eq] at h
  exact h.suffix

omit [DecidableEq K] in
theorem Returns.same (h : Returns u es) {v : Node} {z : V E r}
    (hv : Event.ret v ∈ es) (eq : nodeKey v = (z.1,u.p.tag z.2)) :
    v = u.p.node u.state z := by
  obtain ⟨w,rfl⟩ := h.image _ hv
  rw [key_node] at eq
  rw [Prod.ext (Prod.mk.inj eq).1 (u.p.inj (Prod.mk.inj eq).2)]

theorem id_inj {i j : Bool} {a d : ℕ} (he : recordId i a = recordId j d) :
    (i,a) = (j,d) := by
  cases i <;> cases j <;> simp [recordId] at he ⊢ <;> omega

theorem return_dest (n : ℕ) (v : Node) :
    dest n (.ret v) =
      if (nodeKey v).2 < n then some (recordId (nodeKey v).1 (nodeKey v).2) else none := by
  cases v <;> rfl

omit [DecidableEq K] in
theorem Returns.mapped (h : Returns u es) (tags : u.NormalTags)
    (i : Bool) (z : E) (e : Event) (he : e ∈ es) :
    dest u.q.labels.length e = some (recordId i (u.p.tag (.inl z))) ↔
      e = .ret (u.p.node u.state (i,.inl z)) := by
  constructor
  · intro eq
    cases e <;> try contradiction
    case ret v =>
      rw [return_dest] at eq
      split at eq
      · exact congrArg Event.ret (h.same (z:=(i,.inl z)) he (id_inj (Option.some.inj eq)))
      · contradiction
  · rintro rfl
    rw [return_dest,key_node]
    exact ite_eq_left (tags.1 z)

omit [DecidableEq K] in
theorem Returns.safe (h : Returns u es) (tags : u.NormalTags) (fit : u.q.labels.length+r ≤ 2^b)
    (e : Event) (he : e ∈ es) : Size b e := by
  cases e <;> try trivial
  case ret v =>
    have eq : Parser.label v = (nodeKey v).2 := by cases v <;> rfl
    obtain ⟨w,rfl⟩ := h.image _ he
    rw [Size,eq,key_node]
    cases w.2 with
    | inl z => have := tags.1 z;omega
    | inr j => simp only [tags.2 j];omega

end WMI.GX.Net.Physical.Book.Link.Edit
