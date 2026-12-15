import WMI.SearchNetwork
import WMI.SearchGeometry

/-!
# From a deficient GX boundary to a particular decoded search path

Build median cuts from the live basis positions in both dictionaries.
There are at most 8r internal cuts in total, of height at most log₂(r)+3.
The recursive doubling search run on these cuts, after the computed
distance/price update, produces an actual visible zero-length route.
The conclusion concerns semantic control and path extraction, not the
charge for the full implementation of the recursive controller.
-/
namespace WMI.GX.Net.Priority

open WMI.Search WMI.Search.Cut WMI.Search.Geometry WMI.Search.Recursive
variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}

def occupied (p : Priority E r) (s : c.At) : List ℕ :=
  (List.finRange r).map (fun i => p.rank (.source false (p.tag (s.b₀ i)))) ++
  (List.finRange r).map (fun i => p.rank (.target true (p.tag (s.b₁ i))))

theorem occupied_size (p : Priority E r) (s : c.At) : (p.occupied s).length = 2*r := by
  simp [occupied,two_mul]

variable [DecidableEq E] [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem exchange_ends {i : Bool} {g t : ℕ}
    (h : (freeze hp ht hl mask cut).edge i g t = true) :
    (i = false ∧ ∃ j, g = p.tag (s.b₀ j)) ∨ (i = true ∧ ∃ j, t = p.tag (s.b₁ j)) := by
  obtain ⟨a,ha,_,hs,hd⟩ := (adj_iff hp ht hl mask cut).mp ((Bool.and_eq_true _ _).mp h).1
  cases ha with
  | back e hm => simp [Net.back,node,hm] at hs
  | forward e hm => simp [Net.forward,node,hm] at hs
  | left e j _ _ =>
    simp only [Net.left,p.basic_left] at hs
    obtain ⟨rfl,rfl⟩ := Node.source.inj hs
    exact .inl ⟨rfl,j,rfl⟩
  | right e j _ _ =>
    simp only [Net.right,p.basic_right] at hd
    obtain ⟨rfl,rfl⟩ := Node.target.inj hd
    exact .inr ⟨rfl,j,rfl⟩

def endpoints (cols : Seen) :
    let f := freeze hp ht hl mask cut
    Positions f.rank (f.row cols) r where
  slots := p.occupied s
  sparse := (p.occupied_size s).le
  left := by
    intro g t h
    have he := ((freeze hp ht hl mask cut).mem_row cols _ _ _).mp h
    rcases exchange_ends hp ht hl mask cut he.2 with ⟨_,j,rfl⟩ | ⟨h,_⟩
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,by simp,rfl⟩))
    · contradiction
  right := by
    intro g t h
    have he := ((freeze hp ht hl mask cut).mem_row cols _ _ _).mp h
    rcases exchange_ends hp ht hl mask cut he.2 with ⟨h,_⟩ | ⟨_,j,rfl⟩
    · contradiction
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,by simp,rfl⟩))

def atoms : Atoms (freeze hp ht hl mask cut).dag r :=
  let f := freeze hp ht hl mask cut
  ⟨endpoints hp ht hl mask cut (f.cols.filter (fun v => decide (f.cut ≤ f.rank v))),
   endpoints hp ht hl mask cut f.cols⟩

def scheduled :
    Option (ℕ × List Event) :=
  let f := freeze hp ht hl mask cut
  let A := atoms hp ht hl mask cut
  recursiveDoubling A.upper A.lower r labels.length f.dag (p.seeds s f) [] []

theorem scheduled_exact :
    let f := freeze hp ht hl mask cut
    scheduled hp ht hl mask cut = doubling r labels.length f.dag (p.seeds s f) [] [] :=
  recursive_doubling_eq _ _ _ _ _ _ _ _

include hp ht in
theorem next_route [Fintype E] {top : ℕ}
    (hbound : ∀ i z, p.t i (p.tag z) ≤ top)
    (hd : 0 < s.deficit)
    (hex : ∀ i j e, s.b₀ i = .inr j → s.A₀ i (.inl e) ≠ 0 → x (.inl e) < x (.inr j)) :
    let dist := Dist.run (edges s x y labels) (initial s) (Fintype.card (V E r))
    ∃ D : ℕ, 0 < D ∧ D < 5*r+1 ∧
      (∃ i k, s.b₁ i = .inr k ∧ dist (true,.inr k) = D) ∧
      (∀ i k, s.b₁ i = .inr k → D ≤ dist (true,.inr k)) ∧
      ∃ hp' : Prices c s (lowerPrice x (fun z => dist (false,z)) D)
        (raisePrice y (fun z => dist (true,z)) D) (Δ+D),
      ∃ ht' : (p.next labels dist top D).Valid s
        (lowerPrice x (fun z => dist (false,z)) D) (raisePrice y (fun z => dist (true,z)) D),
      let A := atoms hp' ht' hl (fun _ _ => false) cut
      (cuts A.upper + cuts A.lower ≤ 8*r ∧ max (height A.upper) (height A.lower) ≤ r.log2+3) ∧
      ∃ cap events, scheduled hp' ht' hl (fun _ _ => false) cut = some (cap,events) ∧
      ∃ ps, Stack.exchanges events = some ps ∧ ps ≠ [] ∧ ps.length % 2 = 0 ∧
        Stack.Alternating ps.reverse false ∧ (Stack.back ps.reverse).Nodup ∧
        ∃ i k : Fin r, s.b₁ i = .inr k ∧ ∃ vs,
        TightRoute (p.next labels dist top D) s (lowerPrice x (fun z => dist (false,z)) D)
          (raisePrice y (fun z => dist (true,z)) D) (fun _ _ => false) ((true,.inr k) :: vs) ∧
        ((true,.inr k) :: vs).map ((p.next labels dist top D).node s) = Stack.back ps.reverse := by
  obtain ⟨D,hD,hmax,⟨i,k,hi,hk⟩,hmin,hp',ht',cap,ev,hit,win⟩ :=
    next_success hp ht hl hbound hd hex cut
  refine ⟨D,hD,hmax,⟨i,k,hi,hk⟩,hmin,hp',ht',Atoms.size _,cap,ev,?_,?_⟩
  · rw [scheduled_exact]; exact hit
  · exact doubling_route hp' ht' hl _ cut (Nat.zero_lt_of_lt k.isLt) hit win

end WMI.GX.Net.Priority
