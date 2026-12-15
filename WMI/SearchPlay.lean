import WMI.SearchSweep

/-!
# Chronological replay of failed scans and successful descents

The state records a real return stack and irreversible visited marks.
At every descent from a source, the next target is exactly the first
unmarked candidate of the original priority row. At every source return
the corresponding scan is empty. This holds through the prefix ending
at the first success, even when speculative exploration continued.
-/
namespace WMI.Search.Cut.Frozen
open Stack
variable {f : Frozen} {m u n : Marks} {vs ws : Seen} {es tail : List Event}
variable {s t r : Seen} {v w : Node}

def Extends (f : Frozen) (m n : Marks) : Prop := ∀ v, f.Was m v → f.Was n v

theorem Sweep.keeps (p : f.Sweep vs m es n) : f.Extends m n := by
  induction p with
  | nil => exact fun _ h => h
  | skip _ _ ih => exact ih
  | hit _ _ _ h₁ h₂ => exact fun z h => h₂ _ (h₁ z ((f.was_mark _ _ _).mpr (.inr h)))

theorem Sweep.done (p : f.Sweep vs m es n) : ∀ v ∈ vs, f.Was n v := by
  induction p with
  | nil => simp
  | skip seen rest ih =>
    rw [List.forall_mem_cons]; exact ⟨rest.keeps _ seen,ih⟩
  | hit _ sub rest _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨rest.keeps _ (sub.keeps _ ((f.was_mark _ _ _).mpr (.inl rfl))), ih⟩

def nextChild (f : Frozen) (m : Marks) (v : Node) :=
  (f.kids v).find? (fun w => decide (¬f.Was m w))

def rowScan (f : Frozen) (m : Marks) (i : Bool) (g : Nat) :=
  (f.row f.cols i g).find? (fun j => decide (¬ f.Was m (.target i j)))

theorem next_source (f : Frozen) (m : Marks) (i : Bool) (g : Nat) :
    f.nextChild m (.source i g) = (f.rowScan m i g).map (.target i) := by
  rw [nextChild,kids,List.find?_map]; rfl

def Requested (f : Frozen) (s : Seen) (m : Marks) (v : Node) : Prop :=
  match s with
  | [] => ∃ g, v = .source false g
  | a :: _ => f.nextChild m a = some v

theorem Requested.scan {i : Bool} {j : Nat} (h : f.Requested s m (.target i j)) :
    ∃ g rest, s = .source i g :: rest ∧ f.rowScan m i g = some j := by
  cases s with
  | nil => obtain ⟨_,he⟩ := h; cases he
  | cons a rest =>
    change f.nextChild m a = _ at h
    cases a with
    | target k t =>
      have he := List.mem_of_find?_eq_some h
      simp only [kids] at he
      split at he <;> simp at he
    | source k g =>
      rw [next_source] at h
      cases he : f.rowScan m k g with
      | none => rw [he] at h; contradiction
      | some l =>
        rw [he,Option.map_some,Option.some.injEq] at h
        obtain ⟨rfl,rfl⟩ := Node.target.inj h
        exact ⟨g,rest,rfl,he⟩

inductive Action (f : Frozen) : Seen → Marks → Event → Seen → Marks → Prop
  | marker (m : Marks) (serial : Nat) : Action f [] m (.marker serial) [] m
  | enter {s : Seen} {m : Marks} {i : Bool} {g : Nat}
      (fresh : ¬ f.Was m (.source i g)) (req : f.Requested s m (.source i g)) :
      Action f s m (.enter i g) (.source i g :: s) (f.mark m (.source i g))
  | expose {s : Seen} {m : Marks} {i : Bool} {g j : Nat}
      (fresh : ¬ f.Was m (.target i j)) (scan : f.rowScan m i g = some j) :
      Action f (.source i g :: s) m (.expose i j)
        (.target i j :: .source i g :: s) (f.mark m (.target i j))
  | reject {s : Seen} {m : Marks} {j : Nat} (ineligible : f.mate false j = false) :
      Action f (.target false j :: s) m (.reject false j) (.target false j :: s) m
  | win {s : Seen} {m : Marks} {j : Nat} (terminal : f.mate true j = false) :
      Action f (.target true j :: s) m (.success j) (.target true j :: s) m
  | pop {s : Seen} {m : Marks} {v : Node} (exhausted : f.nextChild m v = none) :
      Action f (v::s) m (.ret v) s m

inductive Plays (f : Frozen) : Seen → Marks → List Event → Seen → Marks → Prop
  | nil (s : Seen) (m : Marks) : Plays f s m [] s m
  | cons {s t r : Seen} {m u n : Marks} {e : Event} {es : List Event}
      (a : Action f s m e t u) (b : Plays f t u es r n) : Plays f s m (e::es) r n

theorem Plays.append (a : f.Plays s m es t u) (b : f.Plays t u tail r n) :
    f.Plays s m (es ++ tail) r n := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

theorem Plays.take (a : f.Plays s m es t u) (h : tail <+: es) :
    ∃ r n, f.Plays s m tail r n := by
  obtain ⟨ys,rfl⟩ := h
  induction tail generalizing s m with
  | nil => exact ⟨_,_,.nil s m⟩
  | cons e tail ih =>
    cases a with
    | cons step rest =>
      obtain ⟨r,n,hp⟩ := ih rest
      exact ⟨r,n,.cons step hp⟩

theorem plays_open (fresh : ¬ f.Was m v) (req : f.Requested s m v) :
    f.Plays s m (opening f.mate v) (v::s) (f.mark m v) := by
  cases v with
  | source i g => exact .cons (.enter fresh req) (.nil _ _)
  | target i j =>
    obtain ⟨g,rest,rfl,hscan⟩ := req.scan
    cases hm : f.mate i j <;> cases i <;> simp [opening,hm]
    · exact .cons (.expose fresh hscan) (.cons (.reject hm) (.nil _ _))
    · exact .cons (.expose fresh hscan) (.cons (.win hm) (.nil _ _))
    · exact .cons (.expose fresh hscan) (.nil _ _)
    · exact .cons (.expose fresh hscan) (.nil _ _)

def Pending (f : Frozen) (s : Seen) (m : Marks) (vs : Seen) : Prop :=
  match s with
  | [] => ∀ v ∈ vs, ∃ g, v = .source false g
  | a :: _ => ∃ prev, f.kids a = prev ++ vs ∧ ∀ v ∈ prev, f.Was m v

theorem Pending.current (p : f.Pending s m (v::vs)) (fresh : ¬ f.Was m v) :
    f.Requested s m v := by
  cases s with
  | nil => exact p v (by simp)
  | cons a s =>
    obtain ⟨prev,hp,hw⟩ := p
    exact List.find?_eq_some_iff_append.mpr
      ⟨by simp [fresh],prev,vs,hp,fun z hz => by simp [hw z hz]⟩

theorem Pending.after (p : f.Pending s m (v::vs)) (ext : f.Extends m n)
    (seen : f.Was n v) : f.Pending s n vs := by
  cases s with
  | nil => exact fun z hz => p z (List.mem_cons_of_mem _ hz)
  | cons a s =>
    obtain ⟨prev,hp,hw⟩ := p
    refine ⟨prev ++ [v], by simp [hp], ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact ext _ (hw _ hz)
    · rw [List.mem_singleton.mp hz]; exact seen

theorem Sweep.play (h : f.Sweep vs m es n) (p : f.Pending s m vs) :
    f.Plays s m es s n := by
  induction h generalizing s with
  | nil => exact .nil _ _
  | skip seen _ ih => exact ih (p.after (fun _ h => h) seen)
  | @hit v vs m u n body tail fresh sub rest ih₁ ih₂ =>
    have h₀ := plays_open fresh (p.current fresh)
    have h₁ := ih₁ (s:=v::s) ⟨[],rfl,by simp⟩
    have hex : f.nextChild u v = none := by
      apply List.find?_eq_none.mpr
      intro z hz
      simp [sub.done z hz]
    have h₂ := ih₂ (p.after (fun z h => sub.keeps _ ((f.was_mark _ _ z).mpr (.inr h)))
      (sub.keeps _ ((f.was_mark _ _ _).mpr (.inl rfl))))
    exact (h₀.append h₁).append (.cons (.pop hex) h₂)

theorem Roots.play {ss : List Seed} (h : f.Roots ss m es n) (p : LeftRoots ss) :
    f.Plays [] m es [] n := by
  induction h with
  | nil => exact .nil _ _
  | @next serial v ss m u n body tail first _ ih =>
    have he := p serial v (List.mem_cons_self ..)
    exact .cons (.marker _ _) ((first.play (s:=[]) (by simpa [Pending] using he)).append
      (ih (fun j w hw => p j w (List.mem_cons_of_mem _ hw))))

theorem answer_prefix (ts : List Tick) : answer ts <+: ts.map Tick.event := by
  induction ts with
  | nil => exact ⟨[],rfl⟩
  | cons a ts ih =>
    simp only [answer,List.map_cons]
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨ys,he⟩ := ih
      exact ⟨ys,by simp [he]⟩

theorem answer_play {ss : List Seed} (hu : f.Unsplit)
    (hs : ∀ a ∈ ss, ∃ v, a.2 = f.part v) (roots : LeftRoots ss) (h l : Seen) :
    ∃ s n, f.Plays [] (h,l) (answer (reference f.dag ss h l)) s n := by
  obtain ⟨n,hh⟩ := reference_sweep hu ss hs h l
  exact (hh.play roots).take (answer_prefix _)

theorem Action.read_step {e : Event} (a : f.Action s m e t u) (h : cost e ≠ .win)
    (es : List Event) : read s (e::es) = read t es := by
  cases a <;> simp [cost,Stack.read] at *

theorem Plays.read_result {ts : List Tick} (p : f.Plays s m (answer ts) t n) :
    read s (answer ts) = .active t ∨ read s (answer ts) = .won t := by
  induction ts generalizing s m with
  | nil =>
    cases p
    exact .inl rfl
  | cons a ts ih =>
    by_cases ha : cost a.event = .win
    · rw [answer,total,ite_eq_left ha] at p ⊢
      generalize a.event = e at ha p ⊢
      cases p with
      | cons he h =>
        cases h
        cases he <;> simp [cost,Stack.read] at *
    · rw [answer,total,ite_eq_right ha] at p ⊢
      cases p with
      | cons he h =>
        rw [he.read_step ha]
        exact ih h

theorem Plays.win_stack {ts : List Tick} (p : f.Plays s m (answer ts) t n)
    (hit : ∃ e ∈ answer ts, cost e = .win) : read s (answer ts) = .won t :=
  p.read_result.resolve_left (no_active _ _ hit _)

theorem Plays.final_no_hit {ss : List Seed} {h l : Seen}
    (p : f.Plays [] (h,l) (answer (reference f.dag ss h l)) t n)
    (empty : ¬∃ e ∈ answer (reference f.dag ss h l), cost e = .win) : t = [] := by
  have whole (ts : List Tick) (h : ¬∃ e ∈ answer ts, cost e = .win) :
      answer ts = ts.map Tick.event := by
    induction ts with
    | nil => rfl
    | cons a ts ih =>
      have ha : total a ≠ .win := fun hw => h ⟨a.event,by simp [answer],hw⟩
      rw [answer,ite_eq_right ha] at h ⊢
      exact congrArg (List.cons _) (ih (fun ⟨e,he,hc⟩ =>
        h ⟨e,List.mem_cons_of_mem _ he,hc⟩))
  have readAll (s : Seen) (ts : List Event) (t : Seen) (m n : Marks)
      (q : f.Plays s m ts t n) (h : ¬∃ e ∈ ts, cost e = .win) :
      read s ts = .active t := by
    induction q with
    | nil => rfl
    | cons step _ ih =>
      rw [step.read_step (fun hw => h ⟨_,by simp,hw⟩)]
      exact ih (fun ⟨e,he,hc⟩ => h ⟨e,List.mem_cons_of_mem _ he,hc⟩)
  have he := readAll _ _ _ _ _ p empty
  rw [whole _ empty] at he
  rcases reference_stack f.dag ss h l with h|⟨v,hh,_⟩
  · exact Result.active.inj (he.symm.trans h)
  · rw [he] at hh; contradiction

end WMI.Search.Cut.Frozen
