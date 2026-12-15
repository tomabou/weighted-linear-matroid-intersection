import WMI.SearchEmitBase

/-!
# Resident support iterator: physical image and accounting

A uniform, exact instantiation of the callback for materialized
ordered rows. This interface does **not** pay for building the rows.
Rows are packed lists of pointers terminated by zero. The mutable
descriptor of each vertex contains its seen bit and a cursor; no
return/backtracking information is present. Each row entry is skipped
at most once. Resumptions can only spend credit earned on entry.
-/
namespace WMI.Search.Emit.CSR
open Cut Cut.Frozen Stack WMI.RAM

variable {b r n p k a : ℕ} {f : Frozen} {v w : Node} {m : Marks} {s t : State b}
variable {x y : Word b → Word b} {xs ys : Seen} {R : Node → Seen}

/-- A concrete address function from the two scalar input headers. -/
def start (r n : ℕ) := 2+n+18*(r*n)+64*(n+r)
def slot (r n : ℕ) (v : Node) := start r n + 64*Parser.label v + 8*knd v

structure Chart (b : ℕ) (f : Frozen) where
  r : ℕ
  n : ℕ
  mid : ℕ
  stop : ℕ
  reserve : start r n ≤ mid
  endBound : mid ≤ stop
  fits : stop < 2^b
  nodes : Finset Node
  closed : ∀ v ∈ nodes, ∀ z ∈ f.kids v, z ∈ nodes
  inRange : ∀ v ∈ nodes, slot r n v + 4 < mid
  left : ℕ
  right : ℕ
  length : ∀ i g, Node.source i g ∈ nodes →
    (f.kids (.source i g)).length ≤ if i then right else left

variable {C : Chart b f}

def Chart.first (C : Chart b f) := start C.r C.n
def Chart.ptr (C : Chart b f) := slot C.r C.n
def Chart.fees (C : Chart b f) : Fees := ⟨64,7*C.left,7*C.right⟩

theorem Chart.lower (C : Chart b f) (v : Node) : C.first ≤ C.ptr v := by
  unfold first ptr slot; omega
theorem Chart.pos (C : Chart b f) : 1 < C.first := by
  unfold first start; omega

theorem Chart.sep (C : Chart b f) (h : v ≠ w) :
    C.ptr v+4 < C.ptr w ∨ C.ptr w+4 < C.ptr v := by
  rcases v with ⟨_|_,g⟩|⟨_|_,g⟩ <;> rcases w with ⟨_|_,t⟩|⟨_|_,t⟩ <;>
    simp [ptr,slot,knd,Parser.label] at h ⊢ <;> omega

def Chart.Row (C : Chart b f) (x : Word b → Word b) (p : ℕ) : Seen → Prop
  | [] => x (word b p) = word b 0
  | w::ws => x (word b p) = word b (C.ptr w) ∧ C.Row x (p+1) ws

theorem Chart.Row.frame (h : C.Row x p xs)
    (lo : C.mid ≤ p) (hi : p+xs.length < C.stop)
    (fr : ∀ z : Word b, C.mid ≤ z.val → z.val < C.stop → y z = x z) :
    C.Row y p xs := by
  have hs := C.fits
  induction xs generalizing p with
  | nil =>
    rw [Row,fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
    exact h
  | cons w ws ih =>
    rw [List.length_cons] at hi
    rw [Row,fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
    exact ⟨h.1,ih h.2 (by omega) (by omega)⟩

def bit (f : Frozen) (m : Marks) (v : Node) : ℕ := if f.Was m v then 1 else 0

structure Chart.Page (C : Chart b f) (x : Word b → Word b) (v : Node) (xs : Seen) : Prop where
  kind : x (word b (C.ptr v+2)) = word b (knd v)
  label : x (word b (C.ptr v+3)) = word b (Parser.label v)
  mate : x (word b (C.ptr v+4)) = word b (leaf f v).toNat
  tape : ∃ p, x (word b (C.ptr v+1)) = word b p ∧ C.mid ≤ p ∧
    p+xs.length < C.stop ∧ C.Row x p xs

structure Chart.Image (C : Chart b f) (x : Word b → Word b) (m : Marks) (R : Node → Seen) : Prop where
  rank : x (word b 0) = word b C.r
  width : x (word b 1) = word b C.n
  mark : ∀ v ∈ C.nodes, x (word b (C.ptr v)) = word b (bit f m v)
  rows : ∀ v ∈ C.nodes, C.Page x v (R v)
  prefixSeen : ∀ v ∈ C.nodes, f.Pending [v] m (R v)

def Chart.balance (C : Chart b f) (m : Marks) (R : Node → Seen) :=
  ∑ v ∈ C.nodes, if f.Was m v then 7*(R v).length else 0

def Chart.hold (C : Chart b f) (x : Word b → Word b) (m : Marks) (k : ℕ) :=
  ∃ R, C.Image x m R ∧ k = C.balance m R

theorem Chart.Image.starting (h : C.Image x ([],[]) R) : C.hold x ([],[]) 0 :=
  ⟨R,h,by simp [balance,Was]⟩

theorem Chart.cap (h : v ∈ C.nodes) : C.ptr v + 4 < 2^b :=
  ((C.inRange v h).trans_le C.endBound).trans C.fits

theorem Chart.stable (fr : ∀ i : Word b, i.val < C.stop → y i=x i)
    (h : C.hold x m k) : C.hold y m k := by
  have h0 := C.pos
  have h1 := C.reserve
  have h2 := C.endBound
  have h3 := C.fits
  have keep (i : ℕ) (hi : i < C.stop) : y (word b i) = x (word b i) :=
    fr _ (by rw [word_exact (hi.trans h3)];exact hi)
  obtain ⟨R,g,rfl⟩ := h
  change start C.r C.n ≤ _ at h1
  change 1 < start C.r C.n at h0
  refine ⟨R,⟨?_,?_,?_,?_,g.prefixSeen⟩,rfl⟩
  · rw [keep _ (by omega),g.rank]
  · rw [keep _ (by omega),g.width]
  · intro v hv
    have hs : C.ptr v + 4 < C.mid := C.inRange v hv
    rw [keep _ (by omega),g.mark v hv]
  · intro v hv
    have hs : C.ptr v + 4 < C.mid := C.inRange v hv
    obtain ⟨a,d,e,p,c,lo,hi,tape⟩ := g.rows v hv
    refine ⟨?_,?_,?_,p,?_,lo,hi,tape.frame lo hi (fun z _ hz => fr z hz)⟩ <;>
      rw [keep _ (by omega)] <;> assumption

theorem Chart.spend (seen : f.Was m v) (hv : v ∈ C.nodes)
    (h : R v = xs ++ ys) :
    C.balance m (Function.update R v ys) + 7*xs.length = C.balance m R := by
  unfold balance
  have single := Finset.sum_ite_eq' C.nodes v (fun _ => 7*xs.length)
  rw [ite_eq_left hv] at single
  rw [← single,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro w _
  by_cases eq : w = v
  · subst w;simp [seen,h,Nat.mul_add]
    omega
  · simp [eq]

theorem Chart.credit (seen : ¬ f.Was m v) (hv : v ∈ C.nodes) :
    C.balance (f.mark m v) R = C.balance m R + 7*(R v).length := by
  unfold balance
  have single := Finset.sum_ite_eq' C.nodes v (fun _ => 7*(R v).length)
  rw [ite_eq_left hv] at single
  rw [← single,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro w _
  by_cases eq : w = v
  · subst w;simp [was_mark,seen]
  · simp [was_mark,eq]

theorem Chart.cost (g : C.Image x m R) (hv : v ∈ C.nodes) :
    7*(R v).length ≤ 7+C.fees.extra (some v) := by
  obtain ⟨pre,h,_⟩ := g.prefixSeen v hv
  have hlen : (R v).length ≤ (f.kids v).length := by rw [h,List.length_append];omega
  rcases v with ⟨i,j⟩|⟨i,j⟩
  · have le := hlen.trans (C.length i j hv)
    cases i <;> simp [fees,Fees.extra] at le ⊢ <;> omega
  · simp [Fees.extra]
    have hr : (f.kids (.target i j)).length ≤ 1 := by rw [kids];split <;> simp
    exact hlen.trans hr

end WMI.Search.Emit.CSR
