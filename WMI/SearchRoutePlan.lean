import WMI.SearchAtomStage

/-!
# Projecting a child without replicating inherited frames

Only active calls enter a child. Each carries its original offset.
One final boundary at the length of the input is essential: if the
child stops early that boundary will not arrive, so unvisited trailing
passives cannot be copied. The private stop is still compared against
the parent budget, which also pays for the reinserted passive events.

A high-to-low call list temporarily replaces an outgoing row request.
The mode bit restores that request at an inherited source return when
the current parent itself has an outgoing cut.
-/
namespace WMI.Search.RouteRAM
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}

def marker (i : ℕ) : Packet := .frame (.marker i)

def plain : Packet → Prop
  | .frame (.marker _) => False
  | _ => True

def passive (rows : Bool) : Token → List Packet
  | .keep (.ret (.source side g)) =>
      (if rows then [.row (.source side g)] else []) ++ [.frame (.ret (.source side g))]
  | .keep e => [.frame e]
  | .plain v | .cross v => [.seed v]

theorem passive_le (rows : Bool) (x : Token) : (passive rows x).length ≤ 2 := by
  cases rows <;> rcases x with (_|_|_|_|_|(_|_))|_|_ <;> simp [passive]

inductive Weave (rows : Bool) : ℕ → List Token → List Packet → List Packet → Prop
  | halt (i : ℕ) (xs : List Token) : Weave rows i xs [] []
  | endAt (i : ℕ) : Weave rows i [] [marker i] []
  | slot {i : ℕ} {xs : List Token} {ys zs : List Packet} (x : Token)
      (next : Weave rows (i+1) xs ys zs) : Weave rows i (x::xs) (marker i::ys) zs
  | add {i j : ℕ} {xs : List Token} {ys zs : List Packet} (x : Token) (before : i < j)
      (next : Weave rows (i+1) xs (marker j::ys) zs) :
      Weave rows i (x::xs) (marker j::ys) (passive rows x ++ zs)
  | copy {i : ℕ} {xs : List Token} {ys zs : List Packet} {y : Packet}
      (ordinary : plain y) (next : Weave rows i xs ys zs) :
      Weave rows i xs (y::ys) (y::zs)

theorem Weave.size (h : Weave rows i xs ys zs) : zs.length ≤ 2*xs.length+ys.length := by
  induction h with
  | halt | endAt => simp
  | slot => rw [List.length_cons,List.length_cons];omega
  | add x _ _ _ => have := passive_le rows x;rw [List.length_append,List.length_cons];omega
  | copy => rw [List.length_cons,List.length_cons];omega

theorem Weave.push (h : Weave rows i xs ys zs) (es : List Packet)
    (no : ∀ e ∈ es, plain e) : Weave rows i xs (es++ys) (es++zs) := by
  induction es with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨fresh,rest⟩ := List.forall_mem_cons.mp no
    exact .copy fresh (ih rest)

theorem short {d : Budget} (le : ∀ i, d i ≤ caps i)
    (he : clip Packet.cost caps ys = clip Packet.cost caps zs) :
    clip Packet.cost d ys = clip Packet.cost d zs := by
  have sub (x : Packet) : x.cost=.idle ∨ x.cost=x.cost := .inr rfl
  rw [←clip_absorb _ _ sub _ _ le ys,he,clip_absorb _ _ sub _ _ le zs]

theorem prepend (pre : List Packet)
    (he : clip Packet.cost caps ys = clip Packet.cost caps zs) :
    clip Packet.cost caps (pre++ys) = clip Packet.cost caps (pre++zs) := by
  induction pre generalizing caps with
  | nil => exact he
  | cons e es ih =>
    have le : ∀ i, debit caps e.cost i ≤ caps i := by
      intro i
      cases e.cost <;> simp only [debit]
      · exact le_rfl
      · exact le_rfl
      · split <;> omega
    rw [List.cons_append,List.cons_append,clip_cons,clip_cons,ih (short le he)]

theorem Weave.truncate (h : Weave rows i xs ys zs) (caps : Budget) :
    ∃ out, Weave rows i xs (clip Packet.cost caps ys) out ∧
      clip Packet.cost caps out = clip Packet.cost caps zs := by
  induction h generalizing caps with
  | halt => exact ⟨_,.halt ..,rfl⟩
  | endAt => exact ⟨_,.endAt _,rfl⟩
  | slot x _ ih =>
    obtain ⟨out,next,eq⟩ := ih caps
    exact ⟨out,.slot x next,eq⟩
  | add x before _ ih =>
    obtain ⟨out,next,eq⟩ := ih caps
    exact ⟨_,.add x before next,prepend _ eq⟩
  | @copy i xs ys zs y ordinary _ ih =>
    rw [clip_cons]
    by_cases stop' : stop caps y.cost=true
    · rw [ite_eq_left stop']
      refine ⟨_,.copy ordinary (.halt ..),?_⟩
      rw [clip_cons,clip_cons,ite_eq_left stop',ite_eq_left stop']
    · obtain ⟨out,next,eq⟩ := ih (debit caps y.cost)
      rw [ite_eq_right stop']
      refine ⟨_,.copy ordinary next,?_⟩
      rw [clip_cons,clip_cons,eq]

def pull (want : Token → Bool) : ℕ → List Token → List Token
  | i,[] => [.keep (.marker i)]
  | i,x::xs =>
    if want x then .keep (.marker i) :: x :: pull want (i+1) xs
    else pull want (i+1) xs

def mixed (rows : Bool) (want : Token → Bool) (body : Token → Skeleton) (x : Token) :=
  if want x then body x else forest Tree.emit (passive rows x)

theorem pull_len (want : Token → Bool) (i : ℕ) (xs : List Token) :
    (pull want i xs).length = 2*xs.countP want+1 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [pull,List.countP_cons]
    split <;> simp only [List.length_cons,ih] <;> omega

theorem first (want : Token → Bool) (i : ℕ) (xs : List Token) :
    ∃ j ys, i ≤ j ∧ j ≤ i+xs.length ∧ pull want i xs = .keep (.marker j)::ys := by
  induction xs generalizing i with
  | nil => exact ⟨i,[],le_rfl,le_rfl,rfl⟩
  | cons x xs ih =>
    rw [pull]
    split
    · exact ⟨i,_,le_rfl,by omega,rfl⟩
    obtain ⟨j,ys,le,hi,eq⟩ := ih (i+1)
    exact ⟨j,ys,by omega,by rw [List.length_cons];omega,eq⟩

structure Family (want : Token → Bool) (body : Token → Skeleton) : Prop where
  delim : ∀ i, body (.keep (.marker i))=.emit (marker i)
  clean : ∀ x, want x=true → ∀ m a, a ∈ (scan (body x) m).1 → plain a

variable {want : Token → Bool} {body : Token → Skeleton}

theorem projection (ok : Family want body) (m : Seen) :
    Weave rows i xs (scan (forest body (pull want i xs)) m).1
      (scan (forest (mixed rows want body) xs) m).1 := by
  induction xs generalizing i m with
  | nil =>
    rw [pull,forest,forest,ok.delim]
    exact .endAt _
  | cons x xs ih =>
    rw [pull,forest]
    by_cases active : want x=true
    · rw [ite_eq_left active,forest,forest,ok.delim,scan.eq_4,scan.eq_4,scan.eq_4,
        mixed,ite_eq_left active]
      exact .slot x ((ih (i:=i+1) _).push _ (ok.clean _ active m))
    · obtain ⟨j,ys,before,_,eq⟩ := first want (i+1) xs
      have next := ih (i:=i+1) m
      rw [eq,forest,ok.delim] at next
      rw [ite_eq_right active,scan.eq_4,mixed,ite_eq_right active,scan_forest,
        eq,forest,ok.delim]
      exact .add x before next

theorem restore (ok : Family want body) (m : Seen) (caps : Budget) :
    ∃ out, Weave rows i xs (clip Packet.cost caps (scan (forest body (pull want i xs)) m).1) out ∧
      clip Packet.cost caps out =
        clip Packet.cost caps (scan (forest (mixed rows want body) xs) m).1 :=
  (projection ok m).truncate caps


def active (rank : Node → ℕ) (cut : ℕ) : Token → Bool
 | .keep _ => false
 | .plain v | .cross v => decide (cut ≤ rank v)

/-- Each inherited occurrence, even a duplicate, supplies at most one
charged child input. Passive frames do not appear in the count. -/
theorem budget (hi lo : Token → Bool) (xs : List Token)
    (disjoint : ∀ x, hi x=true → lo x=false) :
    (pull hi 0 xs).length+(pull lo 0 xs).length ≤ 2*xs.length+2 := by
  rw [pull_len,pull_len]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    have := disjoint x
    cases a : hi x <;> cases b : lo x <;> simp_all only [ite_false,ite_true,
      Bool.false_eq_true,forall_const] <;> omega

end WMI.Search.RouteRAM
