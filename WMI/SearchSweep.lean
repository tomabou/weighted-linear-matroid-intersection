import WMI.SearchRoute

/-!
# Unfolding both regions into a single chronological DFS transcript

Guards use the region's visited set, but a real slot can occur only in
one region. Every source scans its ordered targets in the original row;
a target scans zero or one mate. The result includes failed subtrees and
the speculative suffix following the first terminal.
-/
namespace WMI.Search.Cut.Frozen
open Stack

abbrev Marks := Seen × Seen

def Was (f : Frozen) (m : Marks) (v : Node) : Prop :=
  if f.cut ≤ f.rank v then v ∈ m.1 else v ∈ m.2

instance (f : Frozen) (m : Marks) (v : Node) : Decidable (f.Was m v) := by
  unfold Was; split <;> infer_instance

def mark (f : Frozen) (m : Marks) (v : Node) : Marks :=
  if f.cut ≤ f.rank v then (v :: m.1,m.2) else (m.1,v :: m.2)

theorem was_mark (f : Frozen) (m : Marks) (v w : Node) :
    f.Was (f.mark m v) w ↔ w = v ∨ f.Was m w := by
  by_cases hv : f.cut ≤ f.rank v <;> by_cases hw : f.cut ≤ f.rank w <;>
    simp [Was,mark,hv,hw] <;> intro e <;> subst w <;> contradiction

def kids (f : Frozen) : Node → Seen
  | .source i g => (f.row f.cols i g).map (.target i)
  | .target i t => if f.mate i t then [.source (!i) t] else []

def Unsplit (f : Frozen) :=
  ∀ i g, f.dag.highChildren (.source i g) ++
    table f.dag.columns f.dag.support (.source i g) = f.dag.lowChildren (.source i g)

inductive Sweep (f : Frozen) : Seen → Marks → List Event → Marks → Prop
  | nil (m : Marks) : Sweep f [] m [] m
  | skip {v : Node} {vs : Seen} {m n : Marks} {es : List Event}
      (seen : f.Was m v) (rest : Sweep f vs m es n) : Sweep f (v::vs) m es n
  | hit {v : Node} {vs : Seen} {m u n : Marks} {es tail : List Event}
      (fresh : ¬ f.Was m v) (sub : Sweep f (f.kids v) (f.mark m v) es u)
      (rest : Sweep f vs u tail n) :
      Sweep f (v::vs) m (opening f.mate v ++ es ++ .ret v :: tail) n

variable {f : Frozen} {m u n : Marks} {vs ws : Seen} {es tail : List Event}

theorem Sweep.append (a : f.Sweep vs m es u) (b : f.Sweep ws u tail n) :
    f.Sweep (vs ++ ws) m (es ++ tail) n := by
  induction a with
  | nil => exact b
  | skip hv _ ih => exact .skip hv (ih b)
  | hit hv sub _ _ ih =>
    simp only [List.cons_append,List.append_assoc]
    simpa only [List.append_assoc] using Sweep.hit hv sub (ih b)

theorem Sweep.one {v : Node} (fresh : ¬ f.Was m v)
    (sub : f.Sweep (f.kids v) (f.mark m v) es n) :
    f.Sweep [v] m (opening f.mate v ++ (es ++ [.ret v])) n := by
  simpa only [List.append_assoc] using Sweep.hit fresh sub (.nil _)

theorem low_kids {v : Node} (hv : f.rank v < f.cut) : f.kids v = f.dag.lowChildren v := by
  cases v with
  | source => rfl
  | target i t =>
    by_cases he : f.mate i t = true
    · have h := Nat.lt_trans (f.decrease _ _ he) hv
      simp [kids,Graph.lowChildren,dag,graph,he,h]
    · simp [kids,Graph.lowChildren,dag,graph,he]

theorem low_opens {v : Node} (hv : f.rank v < f.cut) :
    opening f.mate v = opening (fun i t => (f.dag.lowMate i t).isSome) v := by
  cases v with
  | source => rfl
  | target i t =>
    by_cases he : f.mate i t = true
    · have h := Nat.lt_trans (f.decrease _ _ he) hv
      simp [opening,dag,graph,he,h]
    · simp [opening,dag,graph,he]

private theorem low_forest {α : Type} (xs : List α) (label : α → Node) (body : α → Local)
    (ih : ∀ x, ∀ h l, f.Sweep [label x] (h,l) (scan (body x) l).1 (h,(scan (body x) l).2))
    (h l : Seen) :
    f.Sweep (xs.map label) (h,l) (scan (forest body xs) l).1 (h,(scan (forest body xs) l).2) := by
  induction xs generalizing l with
  | nil => exact .nil _
  | cons x xs hh => exact (ih x h l).append (hh _)

theorem low_sweep (f : Frozen) (v : Node) (hv : f.rank v < f.cut) (h l : Seen) :
    let z := scan (visit (lowBody f.dag) v) l
    f.Sweep [v] (h,l) z.1 (h,z.2) := by
  induction v using lowBody.induct f.dag generalizing h l with
  | case1 v ih =>
    dsimp only
    rw [visit,scan]
    split
    next seen => exact .skip (by simp [Was,Nat.not_le.mpr hv,seen]) (.nil _)
    next fresh =>
      rw [lowBody.eq_1,scan.eq_4,scan_forest,scan.eq_4,scan.eq_2]
      have sub := low_forest (f.dag.lowChildren v).attach Subtype.val
        (fun w => visit (lowBody f.dag) w.val)
        (fun w h l => ih w (Nat.lt_trans (f.low_decrease v _ w.property) hv) h l) h (v::l)
      rw [List.attach_map_subtype_val] at sub
      rw [← low_opens hv]
      apply Sweep.one
      · simp [Was,Nat.not_le.mpr hv,fresh]
      · rw [low_kids hv,mark,ite_eq_right (Nat.not_le.mpr hv)]
        exact sub


def run (f : Frozen) (p : Skeleton) (h l : Seen) :=
  direct (lowBody f.dag) (materialize (table f.dag.columns f.dag.support) p) h l

def Records (f : Frozen) (p : Skeleton) (vs : Seen) :=
  ∀ h l, let z := f.run p h l
         f.Sweep vs (h,l) (z.2.1.map Tick.event) (z.1,z.2.2)

theorem Records.seq {p q : Skeleton} (a : f.Records p vs) (b : f.Records q ws) :
    f.Records (.seq p q) (vs ++ ws) := by
  intro h l
  simp only [run,materialize,direct,List.map_append]
  exact (a _ _).append (b _ _)

private theorem records_forest {α : Type} (xs : List α) (label : α → Node)
    (body : α → Skeleton) (ih : ∀ x, f.Records (body x) [label x]) :
    f.Records (forest body xs) (xs.map label) := by
  induction xs with
  | nil => exact fun _ _ => .nil _
  | cons x xs hh => exact (ih x).seq hh

theorem run_frames (f : Frozen) (es : List Event) (h l : Seen) :
    f.run (forest (fun e => .emit (.frame e)) es) h l = (h,es.map Tick.high,l) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [run,forest,materialize,Packet.tokens,direct,expand,List.map_cons,
      List.append_nil,List.singleton_append] at ih ⊢
    rw [ih]

theorem run_seq (f : Frozen) (p q : Skeleton) (h l : Seen) :
    f.run (.seq p q) h l =
      let a := f.run p h l
      let b := f.run q a.1 a.2.2
      (b.1,a.2.1 ++ b.2.1,b.2.2) := rfl

theorem run_frame (f : Frozen) (e : Event) (h l : Seen) :
    f.run (.emit (.frame e)) h l = (h,[.high e],l) := rfl

theorem low_seed (f : Frozen) (v : Node) (hv : f.rank v < f.cut) :
    f.Records (.emit (.seed v)) [v] := by
  intro h l
  simpa [run,materialize,Packet.tokens,forest,direct,expand,List.map_map,
    Function.comp_def,Tick.event] using f.low_sweep v hv h l

private theorem low_packet (f : Frozen) (vs : Seen) (hv : ∀ v ∈ vs, f.rank v < f.cut)
    (h l : Seen) :
    let z := direct (lowBody f.dag) (forest Tree.emit (vs.map Token.cross)) h l
    f.Sweep vs (h,l) (z.2.1.map Tick.event) (z.1,z.2.2) := by
  induction vs generalizing l with
  | nil => exact .nil _
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    simp only [List.map_cons,forest,direct,expand,List.map_append,List.map_map,
      Function.comp_def,Tick.event,List.map_id_fun',id_eq]
    exact (f.low_sweep v hv.1 h l).append (ih hv.2 _)

theorem high_cross (hu : f.Unsplit) (v : Node) :
    ∃ ws, f.kids v = f.dag.highChildren v ++ ws ∧
      f.Records (forest Tree.emit (f.dag.queries v)) ws := by
  cases v with
  | source i g =>
    refine ⟨_,(hu i g).symm,?_⟩
    have hw : ∀ w ∈ table f.dag.columns f.dag.support (.source i g), f.rank w < f.cut := by
      intro w h
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2
    intro h l
    simpa [run,Graph.queries,forest,materialize,Packet.tokens,direct] using f.low_packet _ hw h l
  | target i t =>
    by_cases he : f.mate i t = true
    · by_cases hh : f.cut ≤ f.rank (.source (!i) t)
      · refine ⟨[],by simp [kids,Graph.highChildren,dag,graph,he,hh],?_⟩
        simp [Graph.queries,dag,graph,he,hh,forest]
        exact fun _ _ => .nil _
      · refine ⟨[.source (!i) t],by simp [kids,Graph.highChildren,dag,graph,he,hh],?_⟩
        simp [Graph.queries,dag,graph,he,hh,forest]
        exact (f.low_seed _ (Nat.lt_of_not_ge hh)).seq (ws:=[]) (fun _ _ => .nil _)
    · refine ⟨[],by simp [kids,Graph.highChildren,dag,graph,he],?_⟩
      simp [Graph.queries,dag,graph,he,forest]
      exact fun _ _ => .nil _

theorem high_child {v w : Node} (hw : w ∈ f.dag.highChildren v) :
    f.cut ≤ f.rank w := by
  cases v with
  | source i g =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    exact of_decide_eq_true (List.mem_filter.mp ((f.mem_row _ _ _ _).mp ht).1).2
  | target i t =>
    by_cases he : f.mate i t = true
    · by_cases hh : f.cut ≤ f.rank (.source (!i) t)
      · simp [Graph.highChildren,dag,graph,he,hh] at hw
        subst w; exact hh
      · simp [Graph.highChildren,dag,graph,he,hh] at hw
    · simp [Graph.highChildren,dag,graph,he] at hw

theorem high_opens (f : Frozen) (v : Node) :
    opening f.mate v = opening (fun i t => (f.dag.highMate i t).isSome) v := by
  cases v with
  | source => rfl
  | target i t =>
    by_cases he : f.mate i t = true <;> simp [opening,dag,graph,he]


theorem high_sweep (hu : f.Unsplit) (v : Node) (hv : f.cut ≤ f.rank v) :
    f.Records (highTree f.dag v) [v] := by
  induction v using highTree.induct f.dag with
  | case1 v ih =>
    have upper := records_forest (f.dag.highChildren v).attach Subtype.val
      (fun w => highTree f.dag w.val) (fun w => ih w (high_child w.property))
    rw [List.attach_map_subtype_val] at upper
    obtain ⟨ws,hkids,cross⟩ := high_cross hu v
    intro h l
    have guard_eq (p : Skeleton) :
        f.run (.guard v p) h l = if v ∈ h then (h,[],l) else f.run p (v::h) l := rfl
    dsimp only
    rw [highTree.eq_1,guard_eq]
    split
    next seen => exact .skip (by simp [Was,hv,seen]) (.nil _)
    next fresh =>
      simp only [run_seq,run_frames,run_frame,List.map_append,List.map_map,
        List.map_cons,List.map_nil,Function.comp_def,Tick.event,List.map_id_fun',id_eq]
      rw [← high_opens,← List.append_assoc _ _ [_]]
      apply Sweep.one
      · simp [Was,hv,fresh]
      · rw [hkids,mark,ite_eq_left hv]
        exact (upper _ _).append (cross _ _)

inductive Roots (f : Frozen) : List Seed → Marks → List Event → Marks → Prop
  | nil (m : Marks) : Roots f [] m [] m
  | next {serial : Nat} {v : Vertex} {ss : List Seed} {m u n : Marks} {es tail : List Event}
      (one : Sweep f [forget v] m es u) (rest : Roots f ss u tail n) :
      Roots f ((serial,v)::ss) m (.marker serial :: (es ++ tail)) n

theorem seed_sweep (hu : f.Unsplit) (v : Node) :
    f.Records (match f.part v with
      | .inl w => highTree f.dag w
      | .inr w => .emit (.seed w)) [forget (f.part v)] := by
  unfold part
  by_cases hh : f.cut ≤ f.rank v
  · rw [ite_eq_left hh]; exact high_sweep hu _ hh
  · rw [ite_eq_right hh]; exact f.low_seed _ (Nat.lt_of_not_ge hh)

theorem root_sweep (hu : f.Unsplit) (ss : List Seed)
    (hs : ∀ a ∈ ss, ∃ v, a.2 = f.part v) (h l : Seen) :
    let z := f.run (forest (seedPlan f.dag) ss) h l
    f.Roots ss (h,l) (z.2.1.map Tick.event) (z.1,z.2.2) := by
  induction ss generalizing h l with
  | nil => exact .nil _
  | cons a ss ih =>
    rw [List.forall_mem_cons] at hs
    rcases a with ⟨serial,v⟩
    obtain ⟨w,he⟩ := hs.1
    change v = _ at he
    subst v
    simp only [forest,seedPlan,run_seq,run_frame,List.map_append,List.map_cons,
      List.map_nil,Tick.event,List.cons_append]
    exact .next (seed_sweep hu _ _ _) (ih hs.2 _ _)

theorem reference_sweep (hu : f.Unsplit) (ss : List Seed)
    (hs : ∀ a ∈ ss, ∃ v, a.2 = f.part v) (h l : Seen) :
    ∃ n, f.Roots ss (h,l) ((reference f.dag ss h l).map Tick.event) n :=
  ⟨_,root_sweep hu ss hs h l⟩

end WMI.Search.Cut.Frozen
