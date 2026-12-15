import WMI.GXEditReturns

/-!
# Both prices, both return clocks, and untouched singletons

The sparse update is expressed against the priority and prices of
the *same* stage. Even a singleton root that returned from a failed
attempt is inert at this layer.
-/
namespace WMI.GX.Net.Physical.Book.Link.Edit
open WMI.RAM WMI.Search WMI.GX.Net.Priority

variable {E K F₀ F₁ : Type} [Field K] {r n b cap lo : ℕ} {es : List Event}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c F₀ F₁} [DecidableEq E]

theorem Returns.stamped (h : Returns u es) (top : ℕ) (i : Bool) (e : E) :
    (u.p.editedPriority top es).t i (u.p.tag (.inl e)) =
      stamp top es (u.p.node u.state (i,.inl e)) (u.p.t i (u.p.tag (.inl e))) := by
  have id := u.p.key_node u.state (i,.inl e)
  cases eq : u.p.node u.state (i,.inl e) with
  | source side g =>
    rw [eq,nodeKey,Prod.mk.injEq] at id
    obtain ⟨rfl,rfl⟩ := id
    have avoid : Event.ret (.target side (u.p.tag (.inl e))) ∉ es := by
      intro he
      have := h.same (z:=(side,.inl e)) he rfl
      rw [eq] at this
      contradiction
    simp [editedPriority,avoid,u.p.inj.eq_iff,stamp]
  | target side g =>
    rw [eq,nodeKey,Prod.mk.injEq] at id
    obtain ⟨rfl,rfl⟩ := id
    have avoid : Event.ret (.source side (u.p.tag (.inl e))) ∉ es := by
      intro he
      have := h.same (z:=(side,.inl e)) he rfl
      rw [eq] at this
      contradiction
    simp [editedPriority,avoid,stamp]

def flag (u : Stage c F₀ F₁) (f : V E r → Bool) (es : List Event) : V E r → Bool
  | (i,.inr j) => f (i,.inr j)
  | (i,.inl e) => if Event.ret (u.p.node u.state (i,.inl e)) ∈ es then true else f (i,.inl e)

def old (u : Stage c F₀ F₁) (f : V E r → Bool) (v : V E r) :=
  record u.p u.x u.y f (fun _ => 0) v

def revised (u : Stage c F₀ F₁) (f : V E r → Bool) (es : List Event) (top : ℕ) (v : V E r) :=
  record (u.p.editedPriority top es)
    (u.p.editedLeft u.state es u.x) (u.p.editedRight u.state es u.y)
    (flag u f es) (fun _ => 0) v

theorem key_eq {k l : Key} (hp : k.p = l.p) (ht : k.t = l.t) (he : k.edited = l.edited) :
    k=l := by cases k;cases l;congr

theorem Returns.revised_eq (h : Returns u es) (f : V E r → Bool) (top : ℕ) (i : Bool) (e : E) :
    (revised u f es top (i,.inl e)).key =
      retKey top es (u.p.node u.state (i,.inl e)) (old u f (i,.inl e)).key := by
  apply key_eq
  · rw [retKey.price]
    cases i <;> simp only [revised,old,record,editedLeft,editedRight,Bool.false_eq_true,
      ite_false,ite_true]
    split <;> omega
  · rw [retKey.t]
    exact h.stamped top i e
  · simp only [revised,record,flag,retKey,old]
    split <;> rfl

theorem Returns.quiet (h : Returns u es) (f : V E r → Bool) (top : ℕ) (i : Bool) (j : Fin r) :
    (revised u f es top (i,.inr j)).key = (old u f (i,.inr j)).key := by
  have ex : ∃ k, u.p.tag (.inr k)=u.p.tag (.inr j) := ⟨j,rfl⟩
  simp [revised,old,record,flag,editedLeft,editedRight,editedPriority,h.noSingleton,ex]

def index (u : Stage c F₀ F₁) (v : V E r) := recordId v.1 (u.p.tag v.2)

theorem Returns.slot_after (h : Returns u es) (ht : u.NormalTags)
    (f : V E r → Bool) (top b : ℕ) (v : V E r) :
    applied u.q.labels.length (index u v) top (encoded b (old u f v).key) es =
      encoded b (revised u f es top v).key := by
  rcases v with ⟨i,e|j⟩
  · rw [h.revised_eq]
    exact sparse _ _ _ _ _ (h.once _) (h.mapped ht i e)
  · rw [h.quiet]
    apply idle
    intro e he hit
    have := (dest_ok hit).2.1
    simp only [index,recordId,ht.2] at this
    omega

theorem valid_key (u : Stage c F₀ F₁) (es : List Event) (top : ℕ)
    (clock : ∀ i z, u.p.t i (u.p.tag z) ≤ top)
    (f : V E r → Bool) (v : V E r) :
    (revised u f es top v).key.t ≤ top+es.length :=
  u.p.edit_bound top es v.1 _ (clock v.1 v.2)

end WMI.GX.Net.Physical.Book.Link.Edit
