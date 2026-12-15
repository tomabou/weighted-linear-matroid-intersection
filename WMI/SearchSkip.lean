import WMI.SearchCursor

/-!
# Skipping a prefix of isolated roots

Assuming the prefix is disjoint from the rest and has no incident
arcs, the suffix traversal is identical from a completely blank
visited array. The removed events are exactly marker/enter/return
triples; the old roots incur no charge at any trial of the reduced run.
-/
namespace WMI.Search.Cut.Frozen
open Stack

variable {f : Frozen} {m n u w : Marks} {es tail : List Event}
variable {a b : List Seed} {xs : Seen} {ok : Node → Prop}

def Agree (f : Frozen) (ok : Node → Prop) (m n : Marks) :=
  ∀ v, ok v → (f.Was m v ↔ f.Was n v)

theorem Agree.marked (h : f.Agree ok m n) (v : Node) :
    f.Agree ok (f.mark m v) (f.mark n v) := by
  intro z hz
  rw [was_mark,was_mark,h z hz]

theorem Sweep.agree (h : f.Sweep xs m es n) (h' : f.Sweep xs u tail w)
    (old : f.Agree ok m u) (good : ∀ v ∈ xs, ok v)
    (step : ∀ v, ∀ z ∈ f.kids v, ok z) : es = tail ∧ f.Agree ok n w := by
  induction h generalizing u w tail with
  | nil => cases h'; exact ⟨rfl,old⟩
  | @skip v vs m n es seen rest ih =>
    obtain ⟨hv,hvs⟩ := List.forall_mem_cons.mp good
    cases h' with
    | skip _ rest' => exact ih rest' old hvs
    | hit fresh _ _ => exact False.elim (fresh ((old v hv).mp seen))
  | @hit v vs m t n body tail fresh sub rest ih₁ ih₂ =>
    obtain ⟨hv,hvs⟩ := List.forall_mem_cons.mp good
    cases h' with
    | skip seen _ => exact False.elim (fresh ((old v hv).mpr seen))
    | hit _ sub' rest' =>
      obtain ⟨rfl,eq⟩ := ih₁ sub' (old.marked v) (step v)
      obtain ⟨rfl,eq'⟩ := ih₂ rest' eq hvs
      exact ⟨rfl,eq'⟩

theorem Roots.agree (h : f.Roots a m es n) (h' : f.Roots a u tail w)
    (old : f.Agree ok m u) (good : ∀ x ∈ a, ok (forget x.2))
    (step : ∀ v, ∀ z ∈ f.kids v, ok z) : es = tail ∧ f.Agree ok n w := by
  induction h generalizing u w tail with
  | nil => cases h'; exact ⟨rfl,old⟩
  | next first rest ih =>
    obtain ⟨hv,hvs⟩ := List.forall_mem_cons.mp good
    cases h' with
    | next first' rest' =>
      obtain ⟨rfl,eq⟩ := first.agree first' old (by simpa using hv) step
      obtain ⟨rfl,eq'⟩ := ih rest' eq hvs
      exact ⟨rfl,eq'⟩

def darkTriple (a : Seed) : List Event :=
  match forget a.2 with
  | .source _ g => [.marker a.1,.enter false g,.ret (.source false g)]
  | .target _ t => [.marker a.1,.enter false t,.ret (.source false t)]

theorem dark_length (a : List Seed) : (a.flatMap darkTriple).length = 3 * a.length := by
  induction a with
  | nil => rfl
  | cons v a ih =>
    have h : (darkTriple v).length = 3 := by unfold darkTriple; split <;> rfl
    rw [List.flatMap_cons,List.length_append,ih,h,List.length_cons]
    omega

theorem dark_trim (a : List Seed) (es : List Event) :
    trim (a.flatMap darkTriple ++ es) = a.flatMap darkTriple ++ trim es := by
  induction a with
  | nil => rfl
  | cons v a ih =>
    rw [List.flatMap_cons,List.append_assoc,List.append_assoc]
    unfold darkTriple at *
    split <;> simp only [List.cons_append,List.nil_append,trim,cost,reduceCtorEq,ite_false,ih]

theorem Roots.isolated (h : f.Roots a m es n)
    (dark : ∀ x ∈ a, ∃ g, forget x.2 = .source false g ∧ f.kids (forget x.2) = [])
    (fresh : ∀ x ∈ a, ¬f.Was m (forget x.2))
    (nd : (a.map (fun x => forget x.2)).Nodup)
    (bad : ∀ x ∈ a, ¬ok (forget x.2)) :
    es = a.flatMap darkTriple ∧ f.Agree ok n m := by
  induction h with
  | nil => exact ⟨rfl,fun _ _ => Iff.rfl⟩
  | @next serial v ss m u n body tail first rest ih =>
    obtain ⟨⟨g,hg,hk⟩,dr⟩ := List.forall_mem_cons.mp dark
    obtain ⟨hf,fr⟩ := List.forall_mem_cons.mp fresh
    obtain ⟨hb,br⟩ := List.forall_mem_cons.mp bad
    obtain ⟨hn,ns⟩ := List.nodup_cons.mp nd
    change forget v = .source false g at hg
    change f.kids (forget v) = [] at hk
    cases first with
    | skip seen _ => exact False.elim (hf seen)
    | hit _ sub fin =>
      rw [hk] at sub
      cases sub
      cases fin
      have hv : ∀ x ∈ ss, ¬ f.Was (f.mark m (forget v)) (forget x.2) := by
        intro x hx he
        rcases (f.was_mark _ _ _).mp he with he | he
        · exact hn (List.mem_map.mpr ⟨x,hx,he⟩)
        · exact fr x hx he
      obtain ⟨eq,ag⟩ := ih dr hv ns br
      refine ⟨?_,?_⟩
      · simp [eq,darkTriple,hg,opening]
      · intro z hz
        rw [ag z hz,was_mark]
        exact or_iff_right (fun h => hb (h ▸ hz))

theorem Roots.omit (h : f.Roots (a ++ b) ([],[]) es n) (h' : f.Roots b ([],[]) tail w)
    (dark : ∀ x ∈ a, ∃ g, forget x.2 = .source false g ∧ f.kids (forget x.2) = [])
    (nd : (a.map (fun x => forget x.2)).Nodup)
    (bad : ∀ x ∈ a, ¬ok (forget x.2)) (good : ∀ x ∈ b, ok (forget x.2))
    (step : ∀ v, ∀ z ∈ f.kids v, ok z) :
    es = a.flatMap darkTriple ++ tail := by
  obtain ⟨u,l,r,pre,post,rfl⟩ := h.split_at
  obtain ⟨rfl,ag⟩ := pre.isolated dark (by simp [Was]) nd bad
  exact congrArg _ (post.agree h' ag good step).1


theorem quantity_count (i : Bool) (ts : List Tick) :
    quantity i ts = (answer ts).countP (paid i) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : cost t.event with
    | idle | win => simp [quantity,answer,paid,total,h,ih]
    | charge j =>
      by_cases hi : i = j
      · subst j
        simp [quantity,answer,paid,total,h,ih]
      · simp [quantity,answer,paid,total,h,ih,hi,Ne.symm hi]

theorem dark_charge (i : Bool) (a : List Seed) :
    (a.flatMap darkTriple).countP (paid i) = if i then 0 else a.length := by
  induction a with
  | nil => simp
  | cons v a ih =>
    have he : (darkTriple v).countP (paid i) = if i then 0 else 1 := by
      unfold darkTriple
      split <;> cases i <;> simp [paid,cost]
    rw [List.flatMap_cons,List.countP_append,ih,he,List.length_cons]
    cases i <;> simp [Nat.add_comm]

theorem dark_read (a : List Seed) (es : List Event) :
    Stack.read [] (a.flatMap darkTriple ++ es) = Stack.read [] es := by
  induction a with
  | nil => rfl
  | cons v a ih =>
    rw [List.flatMap_cons,List.append_assoc]
    unfold darkTriple at *
    split <;> simpa only [List.cons_append,List.nil_append,Stack.read,List.head?_cons,ite_true,List.tail_cons] using ih

theorem dark_nowin (a : List Seed) : ¬∃ e ∈ a.flatMap darkTriple, cost e = .win := by
  rintro ⟨e,he,hc⟩
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp he
  unfold darkTriple at hm
  split at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm <;>
    rcases hm with rfl|rfl|rfl <;> cases hc

end WMI.Search.Cut.Frozen
