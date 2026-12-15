import WMI.GXProgram

/-!
# Canonical two-record order and both halves of the update

Every permanent tag (including a singleton) contributes a left record
then a right record. Decoding uses the same sign convention as the
paired key invariant. The value after the signed pass has *raw*
priority; compressing all such priorities gives exactly the next GX
priority function, including ties between the two orientations.
-/
namespace WMI.GX.Net.Physical.Book.Link
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b a D top : ℕ} {s : State b} {X Y : Labels E r}
variable {p : Priority E r} {labels : List E} {d : V E r → ℕ}
variable {f : V E r → Bool}

def ordered (p : Priority E r) (labels : List E) : List (V E r) :=
  (p.allTags labels).flatMap (fun z => [(false,z),(true,z)])

theorem all (p : Priority E r) (hl : ∀ e, e ∈ labels) (v : V E r) : v ∈ ordered p labels :=
  List.mem_flatMap.mpr ⟨v.2,p.all_mem hl _,by rcases v with ⟨i,z⟩; cases i <;> simp⟩

theorem size (p : Priority E r) (labels : List E) :
    (ordered p labels).length = 2*(labels.length+r) := by
  have pair (xs : List (E ⊕ Fin r)) :
      (xs.flatMap (fun z => [(false,z),(true,z)])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons z xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,
        List.length_nil,ih];omega
  rw [ordered,pair]
  simp [Priority.allTags]

def record (p : Priority E r) (X Y : Labels E r) (f : V E r → Bool)
    (d : V E r → ℕ) (v : V E r) : Adjust.Entry :=
  ⟨⟨if v.1 then -(Y v.2) else X v.2, p.t v.1 (p.tag v.2), f v⟩,d v⟩

def raw (p : Priority E r) (X Y : Labels E r) (f : V E r → Bool)
    (d : V E r → ℕ) (top D : ℕ) (v : V E r) :=
  Adjust.update top D (record p X Y f d v)

def normalize (ks : List ℕ) (e : Adjust.Entry) : Adjust.Entry :=
  ⟨{e.key with t := compress ks e.key.t},e.dist⟩

def levels (es : List Adjust.Entry) := es.map fun e => e.key.t

theorem same_old (vs : List (V E r)) (d d' : V E r → ℕ)
    (h : Emit.Old s a (vs.map (record p X Y f d))) :
    Emit.Old s a (vs.map (record p X Y f d')) := by
  intro j e he
  rw [List.getElem?_map] at he
  cases hv : vs[j]? with
  | none => rw [hv] at he;contradiction
  | some v =>
    rw [hv,Option.map_some,Option.some.injEq] at he
    subst e
    exact h j (record p X Y f d v) (by rw [List.getElem?_map,hv];rfl)

theorem prices (v : V E r) :
    (raw p X Y f d top D v).key.p =
      if v.1 then -(raisePrice Y (fun z => d (true,z)) D v.2)
      else lowerPrice X (fun z => d (false,z)) D v.2 := by
  rcases v with ⟨i,z⟩
  cases i <;> simp [raw,Adjust.update,liftBy,record,raisePrice,lowerPrice]
  omega

theorem priority (hl : ∀ e, e ∈ labels) (v : V E r) :
    (raw p X Y f d top D v).key.t =
      p.update labels d top D v.1 (p.tag v.2) := by
  rw [p.update_tag hl]
  rfl

theorem raw_keys (hl : ∀ e, e ∈ labels) :
    levels ((ordered p labels).map (raw p X Y f d top D)) = p.keys labels d top D := by
  rw [levels,List.map_map,ordered,List.map_flatMap,Priority.keys]
  congr 1
  funext z
  simp only [List.map_cons,List.map_nil,Function.comp_apply,priority hl]

theorem compressed (hl : ∀ e, e ∈ labels) (v : V E r) :
    normalize (p.keys labels d top D) (raw p X Y f d top D v) =
      record (p.next labels d top D)
        (lowerPrice X (fun z => d (false,z)) D) (raisePrice Y (fun z => d (true,z)) D)
        (fun _ => false) d v := by
  simp only [normalize,prices,priority hl]
  rfl

theorem normalized (hl : ∀ e, e ∈ labels) :
    let es := (ordered p labels).map (raw p X Y f d top D)
    es.map (normalize (levels es)) =
      (ordered (p.next labels d top D) labels).map
        (record (p.next labels d top D)
          (lowerPrice X (fun z => d (false,z)) D) (raisePrice Y (fun z => d (true,z)) D)
          (fun _ => false) d) := by
  dsimp only
  rw [raw_keys hl,List.map_map]
  exact List.map_congr_left (fun v _ => compressed hl v)

theorem legal (bound : ∀ i z, p.t i (p.tag z) ≤ top) (fit : 5*r+1 < 2^b)
    (cap : ∀ v, d v ≤ 5*r+1)
    (left : ∀ z, Signed.Fits b (lowerPrice X (fun z => d (false,z)) D z))
    (right : ∀ z, Signed.Fits b (-raisePrice Y (fun z => d (true,z)) D z))
    (v : V E r) : Adjust.Legal b top D (record p X Y f d v) := by
  refine ⟨bound _ _,(cap v).trans_lt fit,?_⟩
  rw [←raw,prices]
  split
  · exact right _
  · exact left _

end WMI.GX.Net.Physical.Book.Link
