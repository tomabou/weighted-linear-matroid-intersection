import WMI.SearchStackBridge

/-!
# Online interface to a frozen epoch

Each transition is one query: try a seed if the control stack is
empty, otherwise ask the current vertex for its first fresh child.
The latter is either a single mate or an ordered row query. The reply
does not contain any future visits, success flags, paths or caps.
We derive the complete transition sequence from the frozen DAG and
obtain the accepted events by stopping at the first successful opening.
-/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack

inductive Probe where
  | root (g : ℕ)
  | top (v : Node)
  deriving DecidableEq

def lookup (f : Frozen) (m : Marks) : Probe → Option Node
  | .root g => if f.Was m (.source false g) then none else some (.source false g)
  | .top v => f.nextChild m v

def knd : Node → ℕ
  | .source i _ => 3+i.toNat
  | .target i _ => 5+i.toNat

def openTag : Node → Event
  | .source i g => .enter i g
  | .target i g => .expose i g

def leaf (f : Frozen) : Node → Bool
  | .source _ _ => false
  | .target i t => !f.mate i t

def halt (f : Frozen) : Node → Bool
  | .target true t => !f.mate true t
  | _ => false

def leafEvt : Node → Event
  | .target true t => .success t
  | v => .reject false (Parser.label v)

theorem opens (f : Frozen) (v : Node) :
    opening f.mate v = openTag v :: (if leaf f v then [leafEvt v] else []) := by
  rcases v with ⟨i,g⟩|⟨_|_,g⟩ <;> simp [opening,openTag,leaf,leafEvt,Parser.label]
  all_goals split <;> simp_all

theorem opening_trim (f : Frozen) (v : Node) (es : List Event) :
    trim (opening f.mate v ++ es) = opening f.mate v ++ (if halt f v then [] else trim es) := by
  rcases v with ⟨i,g⟩|⟨_|_,g⟩
  · simp [opening,trim,cost,halt]
  · cases hm : f.mate false g <;> simp [opening,hm,trim,cost,halt]
  · cases hm : f.mate true g <;> simp [opening,hm,trim,cost,halt]

variable {f : Frozen} {vs : Seen} {m n : Marks} {ss : List Seed} {es tail : List Event}

inductive Flight (f : Frozen) : List Seed → Seen → Marks → List Event → Prop
  | done (m : Marks) : Flight f [] [] m []
  | skip {a : Seed} {ss : List Seed} {g : ℕ} {m : Marks} {es : List Event}
      (root : forget a.2 = .source false g)
      (old : f.Was m (.source false g))
      (rest : Flight f ss [] m es) : Flight f (a::ss) [] m (.marker a.1 :: es)
  | begin {a : Seed} {ss : List Seed} {g : ℕ} {m : Marks} {es : List Event}
      (root : forget a.2 = .source false g)
      (new : ¬ f.Was m (.source false g))
      (rest : Flight f ss [.source false g] (f.mark m (.source false g)) es) :
      Flight f (a::ss) [] m (.marker a.1 :: .enter false g :: es)
  | pop {v : Node} {vs : Seen} {ss : List Seed} {m : Marks} {es : List Event}
      (miss : f.nextChild m v = none)
      (rest : Flight f ss vs m es) : Flight f ss (v::vs) m (.ret v :: es)
  | push {v w : Node} {vs : Seen} {ss : List Seed} {m : Marks} {es : List Event}
      (hit : f.nextChild m v = some w)
      (rest : Flight f ss (w::v::vs) (f.mark m w) es) :
      Flight f ss (v::vs) m (opening f.mate w ++ es)

theorem sweep {v : Node} {siblings : Seen} (sub : f.Sweep siblings m es n)
    (pending : f.Pending (v::vs) m siblings)
    (cont : Flight f ss vs n tail) :
    Flight f ss (v::vs) m (es ++ (.ret v :: tail)) := by
  induction sub generalizing v vs tail with
  | nil =>
    refine .pop ?_ cont
    obtain ⟨pre,he,hp⟩ := pending
    rw [List.append_nil] at he
    rw [nextChild,he,List.find?_eq_none]
    exact fun z hz => by simp [hp z hz]
  | skip seen _ ih => exact ih (pending.after (fun _ hw => hw) seen) cont
  | @hit w ws m u n body rest fresh child more ih₁ ih₂ =>
    have now := pending.current fresh
    have history : f.Extends m u :=
      fun z hz => child.keeps z ((f.was_mark m w z).mpr (.inr hz))
    have after := pending.after history (child.keeps w ((f.was_mark ..).mpr (.inl rfl)))
    have next := ih₂ after cont
    have path := ih₁ (v:=w) (vs:=v::vs) ⟨[],rfl,by simp⟩ next
    simp only [List.append_assoc,List.cons_append]
    exact .push now path

theorem flight (h : f.Roots ss m es n) (roots : LeftRoots ss) :
    Flight f ss [] m es := by
  induction h with
  | nil => exact .done _
  | @next serial v ss m u n body rest first _ ih =>
    obtain ⟨g,hv⟩ := roots serial v (List.mem_cons_self ..)
    have other := ih (fun j w hw => roots j w (List.mem_cons_of_mem _ hw))
    rw [hv] at first
    cases first with
    | skip seen h =>
      cases h
      exact .skip (a:=(serial,v)) hv seen other
    | hit fresh sub h =>
      cases h
      have path := sweep (v:=.source false g) (vs:=[]) sub ⟨[],rfl,by simp⟩ other
      simp only [opening,List.append_assoc,List.cons_append,List.nil_append]
      exact .begin (a:=(serial,v)) hv fresh path

end WMI.Search.Emit

