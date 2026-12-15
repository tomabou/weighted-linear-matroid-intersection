import WMI.GXTransitions

/-!
# Live stack, consumed slots and replay on one side

The two sides alternate. This file proves the induction for one
projection: expose/mark and push a successful choice; retire an
ineligible target; lower a failed source and pop its mate on the
other projection; execute all chosen pivots without resetting marks.
The side-pair scheduling rule itself is separate.
-/

namespace WMI.GX.Table

variable {S T K : Type} [Field K]
variable {d : Table S T K} {s : S} {f : T} {top : ℕ}
variable {ms : List (Move S T)} {m : Move S T} {used : T → Bool}

/-- All earlier exposed targets not retired yet lie on the live stack. -/
structure Front (d : Table S T K) (ms : List (Move S T)) (used : T → Bool) : Prop where
  valid : d.Valid
  plan : d.Plan ms
  marks : ∀ m ∈ ms, used m.h = true
  spent : ∀ f, used f = true → (d.tgt f).edited = true ∨ ∃ m ∈ ms, m.h = f

def Below (d : Table S T K) (ms : List (Move S T)) (s : S) : Prop :=
  ∀ m ∈ ms, (d.src s).t < (d.tgt m.h).t

def Dark (d : Table S T K) (s : S) : Prop := ∀ f, ¬ d.Tight s f

def lowerTarget [DecidableEq T] (d : Table S T K) (f : T) (l : ℕ) : Table S T K :=
  {d with tgt := Function.update d.tgt f ((d.tgt f).retire l)}

def lowerSource [DecidableEq S] (d : Table S T K) (s : S) (l : ℕ) : Table S T K :=
  {d with src := Function.update d.src s ((d.src s).retire l)}

theorem start (hd : d.Valid) : Front d [] (fun _ => false) :=
  ⟨hd,⟨by simp,by simp⟩,by simp,by simp⟩

theorem Front.earlier (h : d.Front ms used) (hb : d.Below ms s) (f : T)
    (hu : used f = true) : (d.tgt f).edited = true ∨ (d.src s).t < (d.tgt f).t := by
  rcases h.spent _ hu with he|⟨m,hm,rfl⟩
  · exact .inl he
  · exact .inr (hb m hm)

theorem Front.push [DecidableEq T] (h : d.Front ms used) (hb : d.Below ms m.g)
    (hl : (d.src m.g).edited = false) (ht : d.Tight m.g m.h)
    (hscan : ∀ f, used f = false → d.Tight m.g f → (d.tgt f).t ≤ (d.tgt m.h).t) :
    d.Front (ms ++ [m]) (Function.update used m.h true) := by
  have hp := choose h.valid used hl ht (h.earlier hb) hscan
  refine ⟨h.valid,⟨?_,?_⟩,?_,?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hm|hm
    · exact h.plan.1 v hm
    · rw [List.mem_singleton.mp hm]; exact hp
  · rw [List.pairwise_append]
    refine ⟨h.plan.2, by simp, ?_⟩
    intro u hu v hv
    rw [List.mem_singleton.mp hv]
    exact hb u hu
  · intro u hu
    by_cases he : u.h = m.h
    · simp [he]
    rw [Function.update_of_ne he]
    rcases List.mem_append.mp hu with hm|hm
    · exact h.marks _ hm
    · exact False.elim (he (congrArg Move.h (List.mem_singleton.mp hm)))
  · intro f hf
    by_cases he : f = m.h
    · exact .inr ⟨m,by simp,he.symm⟩
    rw [Function.update_of_ne he] at hf
    rcases h.spent f hf with hx|⟨v,hv,he⟩
    · exact .inl hx
    · exact .inr ⟨v,List.mem_append_left _ hv,he⟩

theorem Front.exhausted (h : d.Front ms used) (hb : d.Below ms s)
    (hl : (d.src s).edited = false) (hex : ∀ f, d.Tight s f → used f = true) : d.Dark s := by
  intro f ht
  have hx := (h.valid _ _ ht.1).failed hl (fun _ => h.earlier hb f (hex f ht))
  exact hx.ne ht.2.symm

section
variable [DecidableEq T]

theorem valid_lowerTarget (hd : d.Valid) (f : T) (l : ℕ) : (d.lowerTarget f l).Valid := by
  intro u v hn
  by_cases he : v = f
  · subst v
    simp only [lowerTarget, Function.update_self]
    exact ((hd u _ hn).retire_target l).1
  · simp only [lowerTarget, Function.update_of_ne he]
    exact hd u _ hn

theorem lowerTarget_tight (hd : d.Valid) (f : T) (l : ℕ) (u : S) (v : T) :
    (d.lowerTarget f l).Tight u v ↔ d.Tight u v ∧ v ≠ f := by
  by_cases he : v = f
  · subst v
    simp only [Tight, lowerTarget, Function.update_self, ne_eq, not_true_eq_false, and_false,
      iff_false]
    rintro ⟨hn,hp⟩
    exact ((hd _ _ hn).retire_target l).2.ne hp.symm
  · simp [Tight,lowerTarget,he]

theorem Chosen.lowerTarget_preserved (hp : d.Chosen m.g m.h) (hd : d.Valid)
    (hne : m.h ≠ f) (l : ℕ) : (d.lowerTarget f l).Chosen m.g m.h := by
  refine ⟨hp.live,(lowerTarget_tight hd f l _ _).mpr ⟨hp.tight,hne⟩,?_⟩
  intro u hu
  obtain ⟨ht,hn⟩ := (lowerTarget_tight hd f l _ _).mp hu
  simp only [lowerTarget, Function.update_of_ne hne, Function.update_of_ne hn]
  exact hp.highest _ ht

theorem Plan.lowerTarget_preserved (hp : d.Plan ms) (hd : d.Valid)
    (hf : ∀ m ∈ ms, m.h ≠ f) (l : ℕ) : (d.lowerTarget f l).Plan ms := by
  refine ⟨fun u hu => Chosen.lowerTarget_preserved (hp.1 u hu) hd (hf u hu) l, ?_⟩
  apply List.Pairwise.imp_of_mem _ hp.2
  intro u v hu _ h
  simp only [lowerTarget, Function.update_of_ne (hf u hu)]
  exact h

theorem Front.reject (h : d.Front ms used) (hf : used f = false) (l : ℕ) :
    (d.lowerTarget f l).Front ms (Function.update used f true) := by
  have hne (m : Move S T) (hm : m ∈ ms) : m.h ≠ f := by
    intro he
    have := h.marks _ hm
    simp [he,hf] at this
  refine ⟨valid_lowerTarget h.valid f l, h.plan.lowerTarget_preserved h.valid hne l, ?_, ?_⟩
  · intro m hm; rw [Function.update_of_ne (hne _ hm),h.marks _ hm]
  · intro v hv
    by_cases he : v = f
    · exact .inl (by simp [lowerTarget,he,Key.retire])
    rw [Function.update_of_ne he] at hv
    simp only [lowerTarget,Function.update_of_ne he]
    exact h.spent _ hv

theorem Front.pop (h : d.Front (ms ++ [m]) used) (l : ℕ) :
    (d.lowerTarget m.h l).Front ms used := by
  obtain ⟨hw,_,hl⟩ := List.pairwise_append.mp h.plan.2
  have hm := (h.plan.1 m (by simp)).tight
  have ho := ((h.valid _ _ hm.1).2 hm.2).1
  have hne (u : Move S T) (hu : u ∈ ms) : u.h ≠ m.h := by
    intro he
    have := hl u hu m (by simp)
    rw [he] at this
    omega
  have hp : d.Plan ms := ⟨fun u hu => h.plan.1 u (List.mem_append_left _ hu),hw⟩
  refine ⟨valid_lowerTarget h.valid _ _, hp.lowerTarget_preserved h.valid hne l,
    fun u hu => h.marks u (List.mem_append_left _ hu), ?_⟩
  intro v hv
  by_cases he : v = m.h
  · exact .inl (by simp [lowerTarget,he,Key.retire])
  simp only [lowerTarget, Function.update_of_ne he]
  rcases h.spent v hv with hx|⟨u,hu,huv⟩
  · exact .inl hx
  rcases List.mem_append.mp hu with hm'|hm'
  · exact .inr ⟨u,hm',huv⟩
  · exact False.elim (he (huv.symm.trans (congrArg Move.h (List.mem_singleton.mp hm'))))

end

theorem Front.dead [DecidableEq S] (h : d.Front ms used) (hb : d.Below ms s)
    (hl : (d.src s).edited = false) (hex : ∀ f, d.Tight s f → used f = true)
    (hmax : ∀ f, (d.tgt f).t ≤ top) : (d.lowerSource s top).Front ms used := by
  have hne (m : Move S T) (hm : m ∈ ms) : m.g ≠ s := by
    have hp := (h.plan.1 m hm).tight
    have ho := ((h.valid _ _ hp.1).2 hp.2).1
    have hu := hb m hm
    intro he
    rw [he] at ho
    omega
  refine ⟨?_,⟨?_,?_⟩,h.marks,h.spent⟩
  · intro u v hn
    by_cases hu : u = s
    · subst u
      simp only [lowerSource, Function.update_self]
      exact (h.valid _ _ hn).retire_source hl (fun he => h.earlier hb _ (hex _ ⟨hn,he⟩)) (hmax v)
    · simp only [lowerSource, Function.update_of_ne hu]
      exact h.valid _ _ hn
  · intro m hm
    have hc := h.plan.1 _ hm
    have hv := hne _ hm
    constructor
    · simp only [lowerSource,Function.update_of_ne hv]; exact hc.live
    · simp only [Tight,lowerSource,Function.update_of_ne hv]; exact hc.tight
    · intro v ht
      simp only [Tight,lowerSource,Function.update_of_ne hv] at ht
      exact hc.highest v ht
  · apply List.Pairwise.imp_of_mem _ h.plan.2
    intro u v _ hv hlt
    simp only [lowerSource,Function.update_of_ne (hne v hv)]
    exact hlt


/-- A failed root cannot become active again by a scan or a price
change at another source. -/
theorem Dark.lowerTarget [DecidableEq T] (h : d.Dark s) (hd : d.Valid) (f : T) (l : ℕ) :
    (d.lowerTarget f l).Dark s :=
  fun v hv => h v ((lowerTarget_tight hd f l s v).mp hv).1

theorem Dark.lowerSource [DecidableEq S] (h : d.Dark s) {u : S} (hne : s ≠ u) (l : ℕ) :
    (d.lowerSource u l).Dark s := by
  intro v hv
  simp only [Tight,Table.lowerSource,Function.update_of_ne hne] at hv
  exact h _ hv

variable [DecidableEq S] [DecidableEq T]

theorem Dark.flip (h : d.Dark s) (hd : d.Valid) (hp : d.Chosen m.g m.h) (right : Bool) :
    (d.flip right m.g m.h m.level).Dark s := by
  have hn : s ≠ m.g := by
    intro he; subst s; exact h _ hp.tight
  intro v hv
  have he := hp.tight.2
  simp only [Tight,Table.flip,slotPivot,Matrix.of_apply,ite_eq_right hn,
    Function.update_of_ne hn] at hv
  by_cases hm : v = m.h
  · subst v
    have hs : d.a s m.h ≠ 0 := by
      intro hz
      simp [hz] at hv
    have hu := (hd _ _ hs).1
    simp only [Function.update_self,Key.retire] at hv
    omega
  · rw [ite_eq_right hm,Function.update_of_ne hm] at hv
    have hz : d.a s v = 0 := by
      by_contra hne
      exact h _ ⟨hne,hv.2⟩
    have hs : d.a s m.h ≠ 0 := by
      intro ha
      simp [hz,ha] at hv
    have hg : d.a m.g v ≠ 0 := by
      intro ha
      simp [hz,ha] at hv
    have hu := (hd _ _ hs).1
    have ht := (hd _ _ hg).1
    exact h _ ⟨hs, by omega⟩

/-- Consumed flags are *not* reset by a successful augmentation. -/
theorem Front.tail (h : d.Front (m::ms) used) (right : Bool) :
    (d.flip right m.g m.h m.level).Front ms used := by
  have hp := h.plan.1 m (by simp)
  refine ⟨hp.flip_valid h.valid right m.level, h.plan.tail h.valid right,
    fun v hv => h.marks v (List.mem_cons_of_mem _ hv), ?_⟩
  intro v hv
  by_cases he : v = m.h
  · exact .inl (by simp [Table.flip,he,Key.retire])
  simp only [Table.flip,Function.update_of_ne he]
  rcases h.spent _ hv with hx | ⟨u,hu,huv⟩
  · exact .inl hx
  rcases List.mem_cons.mp hu with hu|hu
  · subst u; exact False.elim (he huv.symm)
  · exact .inr ⟨u,hu,huv⟩

theorem Front.complete [DecidableEq K] (h : d.Front ms used) (right : Bool) :
    ∃ d', d.replay right ms = some d' ∧ d'.Front [] used ∧
      (∀ s, d.Dark s → d'.Dark s) ∧
      (∀ f, used f = true → (d'.tgt f).edited = true) := by
  induction ms generalizing d with
  | nil =>
    refine ⟨d,rfl,h,fun _ hx => hx,?_⟩
    intro f hf
    simpa using h.spent f hf
  | cons m ms ih =>
    have hp := h.plan.1 m (by simp)
    obtain ⟨d',hr,hf,hd,hu⟩ := ih (h.tail right)
    rw [replay,ite_eq_right (not_or.mpr ⟨hp.tight.1,not_not.mpr hp.tight.2⟩)]
    exact ⟨d',hr,hf,fun u h₀ => hd u (h₀.flip h.valid hp right),hu⟩

end WMI.GX.Table

