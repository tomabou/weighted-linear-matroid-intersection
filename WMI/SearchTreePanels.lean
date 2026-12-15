import WMI.SearchTreeQuota

/-!
# Two panels at each non-leaf boundary

A panel is indexed by a static location, never by an answer list. Its
loads are quantified only over the indicated sizes and source subsets,
with no order, distinctness, or completeness assumption on the queries.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}

def leftBase (G : Grid b) (p h : ℕ) := p+delta G h+G.step+G.step
def ioBase (G : Grid b) (p h : ℕ) := p+delta G h+G.step
def outBase (G : Grid b) (p h : ℕ) := middle G (p+delta G h)
def nextBase (G : Grid b) (p h : ℕ) := p+delta G h+G.step+G.step+G.step

structure Slice (g f : Frozen) (low high : ℕ) : Prop where
  adjacency : f.adj=g.adj
  rank : f.rank=g.rank
  spent : f.spent=g.spent
  upper : f.cut=high
  cols : f.cols=suffixAt g low

theorem slice_exact (on : On g f) (k : ℕ) : Slice g (Nested.high f k) f.cut k :=
  ⟨on.adjacency,on.rank,on.spent,rfl,on.tail⟩

structure Work (V : Seen) (caps : Budget) (U : ℕ) (ys : List Packet) : Prop where
  length : ys.length≤U
  quota : ∀ i, (Dual.inputs i ys).length ≤ caps i
  sources : ∀ i, ∀ v∈Dual.inputs i ys, v∈V ∧ ∃ g, v=.source i g

theorem Track.work (pass : Track g f V top h U xs) (closed : Closed g V)
    (k : ℕ) (caps : Budget) : Work V caps U (outHigh f k xs caps) := by
  obtain ⟨len,good⟩ := pass.sent closed k caps
  have bound := pass.size
  unfold escrow at bound
  exact ⟨by omega,Quota.quota _ _ _,Quota.member good (Dual.paired _ _ _)⟩

structure Panels (G : Grid b) (V : Seen) (g : Frozen) (s : State b)
    (left right : Cmd) (caps : Budget) (U d : ℕ) : Prop where
  width : 30<2^b
  seam : ∀ h j p, PlaceAt G d (h+1) j p →
    let A := G.twin (j+2^h)
    Lanes.Written s A.addr (A.header (outBase G p h)) ∧ A.addr+9≤d ∧
    leftBase G p h≤A.fst.mask ∧ A.cut≤A.snd.mask ∧
    leftBase G p h≤A.cut ∧ A.cut≤outBase G p h ∧
    2*(U+A.fst.slots.k*b+A.snd.slots.k*b)+G.offset≤G.step
  read : ∀ h j p, PlaceAt G d (h+1) j p →
    let A := G.twin (j+2^h)
    ∀ (f : Frozen), Slice g f (G.cut j) (G.cut (j+2^h)) →
    ∀ ys, Work V caps U ys →
    Dual.Load left Trials.shield s d A.fst (ioBase G p h) A.addr
      (leftBase G p h) A.cut f false ys ∧
    Dual.Load right Trials.shield s d A.snd (ioBase G p h) A.addr
      A.cut (outBase G p h) f true ys

theorem Panels.next (size : Sized G U d) (closed : Closed g V)
    (panels : Panels G V g s left right caps U d)
    (loc : PlaceAt G d (h+1) j p) (cut : f.cut=G.cut j)
    (pass : Track g f V top (h+1) U xs) :
    let k := G.cut (j+2^h)
    (Dual.bus b left right Trials.shield).required s d (G.twin (j+2^h))
      (ioBase G p h) (leftBase G p h) (outBase G p h) (nextBase G p h)
      (Nested.high f k) (outHigh f k xs caps) := by
  intro k
  have block := pass.work closed k caps
  have low := loc.between.2.1
  have hi := loc.between.2.2
  rw [final_end] at hi
  have fit := size.spanFit
  have width := size.gap
  obtain ⟨data,addr,lm,rm,ale,dle,gap⟩ := panels.seam _ _ _ loc
  have ok : Slice g (Nested.high f k) (G.cut j) k := by
    rw [←cut];exact slice_exact pass.base k
  obtain ⟨lft,rgt⟩ := panels.read _ _ _ loc _ ok _ block
  have len := block.length
  refine Dual.actual ⟨data,addr,lft,rgt,?_,lm,rm,panels.width,?_,ale,dle,?_,?_⟩
  all_goals simp only [ioBase,leftBase,outBase,middle,nextBase,outHigh] at *;omega

end WMI.Search.Build
