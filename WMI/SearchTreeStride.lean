import WMI.SearchTreeTrack

/-! # Mapping every recursive call to its allocated command stride -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}

/-- Proof-only relation indexing static scatter locations. The machine
uses only the cursor arithmetic in `Build.generate`. -/
inductive PlaceAt (G : Grid b) (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | root : PlaceAt G d G.height 0 d
  | hi {h j p : ℕ} : PlaceAt G d (h+1) j p → PlaceAt G d h (j+2^h) (p+G.step)
  | lo {h j p : ℕ} : PlaceAt G d (h+1) j p →
      PlaceAt G d h j (p+delta G h+G.step+G.step+G.step)

theorem PlaceAt.between (loc : PlaceAt G d h j p) :
    j+2^h≤2^G.height ∧ d≤p ∧ atEnd G p h+G.step≤G.out d := by
  induction loc with
  | root => simp [Grid.out]
  | hi h0 ih =>
    rw [Nat.pow_succ,final_end] at ih
    rw [high_end]
    omega
  | lo h0 ih =>
    rw [Nat.pow_succ,final_end] at ih
    rw [lower_end]
    omega

theorem start_in (G : Grid b) (p h j : ℕ) :
    p+G.step ≤ (plan G h j p).start + 8*G.n ∧
      (plan G h j p).start ≤ atEnd G p h := by
  have le : G.step≤span h*G.step := Nat.le_mul_of_pos_left _ (span_pos _)
  cases h <;> simp only [plan,Nested.Dispatch.Plan.start,atom,atEnd] <;> omega

structure Sized (G : Grid b) (U d : ℕ) : Prop where
  gap : 12*U+8*G.n+G.offset+2 ≤ G.step
  spanFit : G.out d+2*U < 2^b
  increasing : ∀ x y, x≤y → y≤2^G.height → G.cut x≤G.cut y
  small : ∀ i, i<2^G.height → G.cut i < 2^b

theorem route_fit
    (size : Sized G U d) (below : a+G.step≤p+G.offset)
    (endAt : atEnd G p h+G.step+G.step=e) (fit : e<2^b)
    (rank : ∀ x∈xs, Pull.Item s G.ranks d f.rank x)
    (small : f.cut<2^b) (xl : xs.length≤U)
    (yl : (Nested.result f (Nested.calls f xs) caps).length≤U) :
    RouteFit f s d G.ranks a p (plan G h j p).start (plan G h j p).stop
       (plan G h j p).dst e xs caps := by
  rw [stop,dst]
  have gap := size.gap
  obtain ⟨lo,hi⟩ := start_in G p h j
  exact ⟨rank,small,by omega,by omega,by omega,by omega,by omega,fit⟩

theorem Track.output (pass : Track g f V top h U xs) (closed : Closed g V) (caps : Budget) :
    (Nested.result f xs caps).length≤U := by
  have le := (tape (pass.base.closed closed) pass.nodes caps).1
  have bound := pass.size
  unfold escrow at bound
  omega

structure Tables (G : Grid b) (g : Frozen) (V : Seen) (s : State b) (d : ℕ) : Prop where
  priced : ∀ x, AllIn V x → Pull.Item s G.ranks d g.rank x
  room : G.atoms+32*G.n≤d
  silence : ∀ (f : Frozen) j, On g f → f.cut=G.cut j → j<2^G.height →
    Atom.Silent f (G.cut (j+1))
  classified : ∀ (f : Frozen) j p, On g f → f.cut=G.cut j → PlaceAt G d 0 j p →
    ∀ x, permitted V f (G.cut (j+1)) x → Atom.Entry (atom G p) s (Atom.highMode f) x

theorem leaf_fit (size : Sized G U d) (tab : Tables G g V s d)
    (loc : PlaceAt G d 0 j p) (cut : f.cut=G.cut j)
    (pass : Track g f V (G.cut (j+1)) 0 U xs) :
    LeafFit f s d p xs (atom G p) (p+G.step) (p+G.step+G.step) := by
  obtain ⟨bound,_,le⟩ := loc.between
  simp only [atEnd,span,Nat.pow_zero,Nat.mul_one,show 6-5=1 by rfl,Nat.one_mul] at le
  have gap := size.gap
  have lim := size.spanFit
  have xl := pass.size
  refine ⟨⟨_,tab.silence _ _ pass.base cut bound,pass.limit⟩,
    fun x hx => tab.classified _ _ _ pass.base cut loc _ (pass.active x hx),
    tab.room,?_,?_,by omega,by omega⟩
  all_goals unfold atom;simp only;omega

end WMI.Search.Build

