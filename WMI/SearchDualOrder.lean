import WMI.SearchDualShape

/-!
# Exact order within each of the two orientation-separated rectangles

The two output streams are related to one shared chronological prefix.
An opposite-side row is a no-op for all lanes of this side. Ignoring
such a row does not disturb ownership by the first claimant.
-/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

def fresh (f : Frozen) (prior : Seen) (v : Node) :=
  ((table f.dag.columns f.dag.support v).filter
    (fun x => !(prior.any (fun j => f.dag.support j x)))).map Token.cross

def Responses (f : Frozen) (C : Slots b) : Seen → Seen → Parts → Prop
 | _,[],rs => rs=[]
 | prior,v::vs,rs =>
    C.k ≤ rs.length ∧ C.Clean (rs.take C.k) ∧
    cross C 0 (rs.take C.k)=fresh f prior v ∧
    Responses f C (v::prior) vs (rs.drop C.k)

def Ready (f : Frozen) (i : Bool) (C : Slots b) (prior : Seen) (ys : List Packet) (rs : Parts) :=
  Responses f C prior (inputs i ys) rs

theorem opposite (ne : side v ≠ i) {w : Node} (same : side w=i) :
    fresh f (v::prior) w=fresh f prior w := by
  unfold fresh
  apply congrArg (List.map Token.cross)
  apply List.filter_congr
  intro x hx
  obtain ⟨_,hit⟩ := List.mem_filter.mp hx
  have ok : f.dag.support v x=false := by
    cases v <;> cases w <;> cases x <;> simp_all [Graph.support,side]
  simp [ok]

variable {vs : Seen}

theorem Responses.ignore (h : Responses f C prior vs rs)
    (all : ∀ w ∈ vs, side w=i) (ne : side v ≠ i) :
    Responses f C (v::prior) vs rs := by
  have aux (ps qs : Seen) (eq : ∀ w, side w=i → fresh f ps w=fresh f qs w)
      (valid : Responses f C ps vs rs) : Responses f C qs vs rs := by
    clear h ne
    induction vs generalizing ps qs rs with
    | nil => exact valid
    | cons w ws ih =>
      obtain ⟨one,rest⟩ := List.forall_mem_cons.mp all
      refine ⟨valid.1,valid.2.1,valid.2.2.1.trans (eq _ one),?_⟩
      apply ih rest (w::ps) (w::qs) _ valid.2.2.2
      intro x same
      have e := eq x same
      unfold fresh at e ⊢
      have old := congrArg (List.filter fun y =>
          match y with
          | .cross a => !(f.dag.support w a)
          | _ => false) e
      simp only [List.filter_map,Function.comp_def,List.filter_filter,List.any_cons,
        Bool.not_or] at old ⊢
      simpa only [Bool.and_comm,Bool.and_left_comm,Bool.and_assoc] using old
  exact aux prior (v::prior) (fun _ same => (opposite ne same).symm) h

theorem picked (h : Ready f i C prior (.row v::ys) rs) (hit : side v=i) :
    C.k ≤ rs.length ∧ C.Clean (rs.take C.k) ∧
    cross C 0 (rs.take C.k)=fresh f prior v ∧
    Ready f i C (v::prior) ys (rs.drop C.k) := by
  rw [Ready,show inputs i (.row v::ys)=v::inputs i ys by simp [inputs,Mask.queries,hit]] at h
  exact h

theorem passed (h : Ready f i C prior (.row v::ys) rs) (ne : side v ≠ i) :
    Ready f i C (v::prior) ys rs := by
  rw [Ready,show inputs i (.row v::ys)=inputs i ys by simp [inputs,Mask.queries,ne]] at h
  exact h.ignore (fun _ hw => beq_iff_eq.mp (List.mem_filter.mp hw).2) ne

theorem measured (order : ∀ v ∈ vs, table C.cols f.dag.support v = table f.dag.columns f.dag.support v)
    (valid : Splice.Valid C s p n vs.length)
    (samples : ∀ x ∈ C.cols, Mask.samples s (C.lane x) (p+C.chunk x*n) vs.length =
      Mask.hits (prior.any fun j => f.dag.support j x) (vs.map fun v => f.dag.support v x)) :
    Responses f C prior vs (Cross.rows s p n C.k vs.length) := by
  induction vs generalizing prior p with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp order
    simp only [List.length_cons,Mask.samples,List.map_cons,Mask.hits,List.cons.injEq] at samples
    let row := chunks s p n C.k
    let extra := Cross.rows s (p+1) n C.k vs.length
    have len : row.length=C.k := chunks_length ..
    have take : (row++extra).take C.k=row := by rw [← len];exact List.take_left
    have drop : (row++extra).drop C.k=extra := by rw [← len];exact List.drop_left
    rw [Responses,List.length_cons,Cross.rows,take,drop,List.length_append,len]
    refine ⟨Nat.le_add_right _ _,valid.head,?_,ih rest valid.tail ?_⟩
    · have cur : C.targets row = (table C.cols f.dag.support v).filter
          (fun x => !(prior.any (fun j => f.dag.support j x))) := by
        rw [Slots.targets,table,List.filter_filter]
        apply List.filter_congr
        intro x hx
        unfold Cross.read row
        rw [chunk_get _ _ _ (C.limit x hx)]
        apply Bool.eq_iff_iff.mpr
        simp [Lanes.indices,(C.lane x).isLt,(samples _ hx).1,and_comm]
      rw [here] at cur
      have eq := congrArg (List.map Token.cross) (Slots.unpack valid.head)
      rw [List.map_map,cur] at eq
      exact eq
    · intro x hx
      rw [show p+1+C.chunk x*n=p+C.chunk x*n+1 by omega]
      exact (samples _ hx).2

theorem physical (order : C.cols=targets f i)
    (roles : ∀ v ∈ vs, side v=i)
    (valid : Splice.Valid C s p n vs.length)
    (samples : ∀ x ∈ C.cols, Mask.samples s (C.lane x) (p+C.chunk x*n) vs.length =
      Mask.hits (prior.any fun j => f.dag.support j x) (vs.map fun v => f.dag.support v x)) :
    Responses f C prior vs (Cross.rows s p n C.k vs.length) := by
  refine measured ?_ valid samples
  intro v hv
  rw [order,← roles _ hv,slab]

end WMI.Search.Dual
