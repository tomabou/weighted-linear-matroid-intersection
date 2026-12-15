import WMI.GXBraid

/-!
# A chronological transcript lane

A lane is one orientation of the dictionary. Every address and arc is
resolved by finite slot maps. A target stays marked even as it and its
mate are popped. A source can be entered only at an unedited slot.
The upper bound on the priority clock advances once per transcript
event; unused gaps do not affect comparisons.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {S T E K : Type} [Field K] [DecidableEq K] {r : ℕ}
variable {p : Priority E r} {f : Frozen} {b d : Table S T K}

structure Lane (p : Priority E r) (f : Frozen) (b : Table S T K) where
  side : Bool
  ss : List S
  ts : List T
  sg : S → ℕ
  tg : T → ℕ
  coverS : ∀ a, a ∈ ss
  coverT : ∀ a, a ∈ ts
  injS : Function.Injective sg
  injT : Function.Injective tg
  rows : S → List T
  solo : S → Bool
  allowed : S → Prop
  srcRank : ∀ u, allowed u → f.rank (.source side (sg u)) = 2 * (b.src u).t + 1
  tgtRank : ∀ v, f.rank (.target side (tg v)) = 2 * (b.tgt v).t
  scans : ∀ u, allowed u → ∀ m,
    (b.scan rows (spent f m side tg) u).map tg = f.rowScan m side (sg u)

namespace Lane
variable {a : Lane p f b}
variable {s t : Seen} {m n : Frozen.Marks} {top : ℕ}
variable {i : Bool} {g h : ℕ} {u : S} {v : T}

def plan (a : Lane p f b) (s : Seen) := p.project a.side a.ss a.ts a.sg a.tg s
def marks (a : Lane p f b) (m : Frozen.Marks) := spent f m a.side a.tg

def Ready (a : Lane p f b) (g : ℕ) : Prop :=
  ∃ u, a.sg u = g ∧ a.allowed u ∧ (b.src u).edited = false

def Admissible (a : Lane p f b) (es : List Event) : Prop :=
  ∀ g, Event.enter a.side g ∈ es → a.Ready g

structure Holds (a : Lane p f b) (s : Seen) (m : Frozen.Marks)
    (d : Table S T K) (top : ℕ) : Prop where
  stair : Stair f s m
  epoch : b.Epoch d a.rows (a.plan s) (a.marks m)
  bound : ∀ v, (d.tgt v).t ≤ top
  untouched : ∀ u, ¬f.Was m (.source a.side (a.sg u)) → d.src u = b.src u
  pinned : ∀ v, (d.tgt v).edited = false → d.tgt v = b.tgt v
  issued : ∀ g, Node.source a.side g ∈ s →
    ∃ u, a.sg u = g ∧ a.allowed u ∧ (d.src u).edited = false
  placed : ∀ h, Node.target a.side h ∈ s → ∃ v, a.tg v = h

theorem start (a : Lane p f b)
    (hb : b.Epoch b a.rows [] (fun v => f.spent a.side (a.tg v)))
    (ht : ∀ v, (b.tgt v).t ≤ top) :
    a.Holds [] ([],[]) b top := by
  refine ⟨.nil,?_,ht,fun _ _ => rfl,fun _ _ => rfl,by simp,by simp⟩
  rw [marks,spent_start]
  exact hb

theorem Holds.wait (z : a.Holds s m d top) : a.Holds s m d (top+1) :=
  {z with bound := fun v => Nat.le_succ_of_le (z.bound v)}

theorem Holds.below (z : a.Holds (.source a.side (a.sg u) :: s) m d top)
    (hu : a.allowed u) (hl : (d.src u).edited = false) :
    d.Below (a.plan (.source a.side (a.sg u) :: s)) u := by
  intro w hw
  have htarget := projected_target hw
  have hmem : Node.target a.side (a.tg w.h) ∈ s := (List.mem_cons.mp htarget).resolve_left
    (by simp)
  have ht := (List.pairwise_cons.mp z.stair.order).1 _ hmem
  have chosen := z.epoch.1.plan.1 w hw
  have he := ((z.epoch.1.valid _ _ chosen.tight.1).2 chosen.tight.2).2 chosen.live
  rw [a.srcRank u hu,a.tgtRank] at ht
  rw [z.epoch.2.source u hl,z.pinned _ he]
  omega

theorem Holds.enter (z : a.Holds s m d top)
    (fresh : ¬f.Was m (.source i g)) (req : f.Requested s m (.source i g))
    (ready : i = a.side → a.Ready g) :
    a.Holds (.source i g :: s) (f.mark m (.source i g)) d (top+1) := by
  have st := z.stair.step (.enter fresh req)
  refine ⟨st,?_,z.wait.bound,?_,z.pinned,?_,?_⟩
  · rw [plan,st.braid.source.source,marks,spent_untouched _ _ _ _ _ (by simp)]
    exact z.epoch
  · intro x hx
    exact z.untouched x (fun h => hx ((f.was_mark _ _ _).mpr (.inr h)))
  · intro j hj
    rcases List.mem_cons.mp hj with he|hh
    · obtain ⟨hi,hg⟩ := Node.source.inj he
      obtain ⟨x,hx,ha,he⟩ := ready hi.symm
      refine ⟨x,hx.trans hg.symm,ha,?_⟩
      rw [z.untouched _ (by rw [hi,hx]; exact fresh)]
      exact he
    · exact z.issued j hh
  · intro j hj
    exact z.placed _ ((List.mem_cons.mp hj).resolve_left (by simp))

theorem Holds.expose_other (z : a.Holds (.source i g::s) m d top)
    (fresh : ¬f.Was m (.target i h)) (scan : f.rowScan m i g = some h)
    (hi : i ≠ a.side) :
    a.Holds (.target i h :: .source i g :: s) (f.mark m (.target i h)) d (top+1) := by
  have st := z.stair.step (.expose fresh scan)
  refine ⟨st,?_,z.wait.bound,?_,z.pinned,?_,?_⟩
  · rw [plan,z.stair.braid.source.other p hi,
        ←z.stair.braid.source.source p a.side a.ss a.ts a.sg a.tg i g,marks,
        spent_untouched _ _ _ _ _ (by simp [Ne.symm hi])]
    exact z.epoch
  · intro x hx
    exact z.untouched x (fun h => hx ((f.was_mark _ _ _).mpr (.inr h)))
  · intro j hj
    exact z.issued j ((List.mem_cons.mp hj).resolve_left (by simp))
  · intro j hj
    exact z.placed _ ((List.mem_cons.mp hj).resolve_left (by simp [Ne.symm hi]))

variable [DecidableEq T]

omit [DecidableEq T] in
theorem Holds.read (z : a.Holds (.source a.side g::s) m d top)
    (scan : f.rowScan m a.side g = some h) :
    ∃ u v, a.sg u = g ∧ a.tg v = h ∧ a.allowed u ∧ (d.src u).edited = false ∧
      b.scan a.rows (a.marks m) u = some v := by
  obtain ⟨u,hu,ha,hl⟩ := z.issued g (by simp)
  subst g
  have hx := (a.scans u ha m).trans scan
  change (b.scan a.rows (a.marks m) u).map a.tg = some h at hx
  cases he : b.scan a.rows (a.marks m) u with
  | none => rw [he] at hx; contradiction
  | some v =>
    rw [he] at hx
    exact ⟨u,v,rfl,Option.some.inj hx,ha,hl,he⟩

theorem Holds.expose (z : a.Holds (.source a.side g::s) m d top)
    (fresh : ¬f.Was m (.target a.side h)) (scan : f.rowScan m a.side g = some h) :
    a.Holds (.target a.side h :: .source a.side g :: s)
      (f.mark m (.target a.side h)) d (top+1) := by
  obtain ⟨u,v,rfl,rfl,ha,hl,hf⟩ := z.read scan
  have st := z.stair.step (.expose fresh scan)
  refine ⟨st,?_,z.wait.bound,?_,z.pinned,?_,?_⟩
  · have hp := z.epoch.push hl (z.below ha hl) hf (p.t (!a.side) (a.sg u)+1)
    unfold plan at hp ⊢
    rw [z.stair.braid.source.source] at hp
    rw [z.stair.braid.source.own p _ a.coverS a.coverT a.injS a.injT,marks,spent_update _ _ _ _ a.injT]
    exact hp
  · intro x hx
    exact z.untouched x (fun h => hx ((f.was_mark _ _ _).mpr (.inr h)))
  · intro j hj
    exact z.issued j ((List.mem_cons.mp hj).resolve_left (by simp))
  · intro j hj
    rcases List.mem_cons.mp hj with he|hh
    · exact ⟨v,(Node.target.inj he).2.symm⟩
    · exact z.placed j hh


omit [DecidableEq T] in
theorem Holds.pop_other {w : Node} (z : a.Holds (w :: s) m d top)
    (hex : f.nextChild m w = none) (other : ∀ t, w ≠ .target a.side t) :
    a.Holds s m d (top+1) := by
  refine ⟨z.stair.step (.pop hex),?_,z.wait.bound,z.untouched,z.pinned,
    fun j hj => z.issued _ (List.mem_cons_of_mem _ hj),
    fun j hj => z.placed _ (List.mem_cons_of_mem _ hj)⟩
  have hp := z.epoch
  unfold plan at hp ⊢
  cases w with
  | source =>
    rw [z.stair.braid.source.source] at hp
    exact hp
  | target i t =>
    obtain ⟨j,w,rfl,q⟩ := z.stair.braid.target
    have hne : i ≠ a.side := by intro he; exact other t (by rw [he])
    rw [q.other p hne] at hp
    rw [q.source]
    exact hp

theorem Holds.pop_target (z : a.Holds (.target a.side h :: s) m d top)
    (hex : f.nextChild m (.target a.side h) = none) :
    ∃ v, a.tg v = h ∧ a.Holds s m (d.lowerTarget v top) (top+1) := by
  obtain ⟨j,w,rfl,q⟩ := z.stair.braid.target
  obtain ⟨u,rfl,_,_⟩ := z.issued j (by simp)
  obtain ⟨v,rfl⟩ := z.placed h (by simp)
  refine ⟨v,rfl,z.stair.step (.pop hex),?_,?_,z.untouched,?_,
    fun j hj => z.issued _ (List.mem_cons_of_mem _ hj),
    fun j hj => z.placed _ (List.mem_cons_of_mem _ hj)⟩
  · have hp := z.epoch
    unfold plan at hp ⊢
    rw [q.own p _ a.coverS a.coverT a.injS a.injT] at hp
    rw [q.source]
    exact hp.pop top
  · intro j
    by_cases he : j = v
    · simp [Table.lowerTarget,he,Key.retire]
    · simp only [Table.lowerTarget,Function.update_of_ne he]
      exact z.wait.bound j
  · intro j hj
    by_cases he : j = v
    · simp [Table.lowerTarget,he,Key.retire] at hj
    · simp only [Table.lowerTarget,Function.update_of_ne he] at hj ⊢
      exact z.pinned _ hj

variable [DecidableEq S]

omit [DecidableEq T] in
theorem Holds.pop_source (z : a.Holds (.source a.side g :: s) m d top)
    (hex : f.nextChild m (.source a.side g) = none) :
    ∃ u, a.sg u = g ∧ d.Dark u ∧ a.Holds s m (d.lowerSource u top) (top+1) := by
  obtain ⟨u,rfl,ha,hl⟩ := z.issued g (by simp)
  rw [Frozen.next_source,←a.scans _ ha] at hex
  have hn : b.scan a.rows (a.marks m) u = none := Option.map_eq_none_iff.mp (Option.map_eq_none_iff.mp hex)
  have hb := z.below ha hl
  have st : Stair f s m :=
    ⟨z.stair.braid.tail,z.stair.order.tail, fun j hj => z.stair.marked _ (List.mem_cons_of_mem _ hj)⟩
  refine ⟨u,rfl,z.epoch.failed hl hb hn,st,?_,z.wait.bound,?_,z.pinned,?_,
    fun j hj => z.placed _ (List.mem_cons_of_mem _ hj)⟩
  · have hp := z.epoch.dead hl hb hn z.bound
    unfold plan at hp
    rw [z.stair.braid.source.source] at hp
    exact hp
  · intro j hj
    have hne : j ≠ u := by intro he; subst j; exact hj (z.stair.marked _ (by simp))
    simp only [Table.lowerSource,Function.update_of_ne hne]
    exact z.untouched j hj
  · intro j hj
    obtain ⟨y,hy,ha',he⟩ := z.issued j (List.mem_cons_of_mem _ hj)
    refine ⟨y,hy,ha',?_⟩
    have hne : y ≠ u := by
      rintro rfl
      subst j
      exact (Nat.lt_irrefl _) ((List.pairwise_cons.mp z.stair.order).1 _ hj)
    simp only [Table.lowerSource,Function.update_of_ne hne]
    exact he


def step (a : Lane p f b) (top : ℕ) (d : Table S T K) : Event → Table S T K
  | .ret (.source i g) =>
    if i = a.side then
      match lookupSlot a.ss a.sg g with
      | some u => if a.solo u then d else d.lowerSource u top
      | none => d
    else d
  | .ret (.target i h) =>
    if i = a.side then
      match lookupSlot a.ts a.tg h with
      | some v => d.lowerTarget v top
      | none => d
    else d
  | _ => d

def run (a : Lane p f b) (top : ℕ) (d : Table S T K) : List Event → Table S T K
  | [] => d
  | e::es => a.run (top+1) (a.step top d e) es

theorem Holds.step {e : Event} (z : a.Holds s m d top) (act : f.Action s m e t n)
    (ready : ∀ g, e = .enter a.side g → a.Ready g) :
    a.Holds t n (a.step top d e) (top+1) := by
  cases act with
  | marker => exact z.wait
  | enter fresh req => exact z.enter fresh req (fun he => ready _ (by rw [he]))
  | @expose s m i g h fresh scan =>
    by_cases he : i = a.side
    · subst i; exact z.expose fresh scan
    · exact z.expose_other fresh scan he
  | reject => exact z.wait
  | win => exact z.wait
  | @pop s m w hex =>
    cases w with
    | source i g =>
      have unchanged := z.pop_other hex (by simp)
      by_cases he : i = a.side
      · subst i
        obtain ⟨u,rfl,_,hd⟩ := z.pop_source hex
        simp only [Lane.step,ite_true,lookupSlot_hit a.coverS a.injS]
        split
        · exact unchanged
        · exact hd
      · simp only [Lane.step,ite_eq_right he]
        exact unchanged
    | target i h =>
      by_cases he : i = a.side
      · subst i
        obtain ⟨v,rfl,hv⟩ := z.pop_target hex
        simp only [Lane.step,ite_true,lookupSlot_hit a.coverT a.injT]
        exact hv
      · simp only [Lane.step,ite_eq_right he]
        exact z.pop_other hex (by simp [he])

theorem Holds.run {es : List Event} (z : a.Holds s m d top) (play : f.Plays s m es t n)
    (ready : a.Admissible es) :
    a.Holds t n (a.run top d es) (top + es.length) := by
  induction play generalizing d top with
  | nil => exact z
  | cons act tail ih =>
    have hx := z.step act (fun g he => ready g (by simp [he]))
    rw [Lane.run,List.length_cons,←Nat.add_assoc, Nat.add_right_comm]
    exact ih hx (fun g hg => ready g (List.mem_cons_of_mem _ hg))

theorem replay {es : List Event} (a : Lane p f b)
    (hb : b.Epoch b a.rows [] (fun v => f.spent a.side (a.tg v)))
    (ht : ∀ v, (b.tgt v).t ≤ top)
    (play : f.Plays [] ([],[]) es t n) (ready : a.Admissible es) :
    b.Epoch (a.run top b es) a.rows (a.plan t) (a.marks n) :=
  ((start a hb ht).run play ready).epoch

end Lane
end WMI.GX.Net.Priority
