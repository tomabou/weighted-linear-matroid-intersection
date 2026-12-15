import WMI.SearchCutoffFromRankExec
import WMI.SearchAtomLow
import WMI.GXBridge

/-! A single *odd* cut at each scarce endpoint is sufficient. The
left source has odd rank already; the right target's successor
integer is odd. The proof excludes only exchange arcs, not mate
arcs, which remain available to the atomic traversal. -/
namespace WMI.Search.Cuts
open WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K : Type} [Field K] [DecidableEq K] [DecidableEq E]
variable {r Δ low top : ℕ} {A B : Matrix (Fin r) E K}
variable {c : Scale A B} {s : c.At} {x y : Labels E r} {p : Priority E r}
variable {xs : List E} {mask : Bool → ℕ → Bool}

def scarce (p : Priority E r) (s : c.At) (side : Bool) (j : Fin r) :=
  2*p.t side (p.tag (if side then s.b₁ j else s.b₀ j))+1

omit [DecidableEq K] [DecidableEq E] in
theorem physical_coverage {n : ℕ} {es : List WMI.Adjust.Entry} {keys : List Key}
    (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (tape : ∀ i : Fin es.length,
      WMI.GX.Net.Physical.Book.Link.Rank.rawAt es i=p.t (Cuts.side i) (permanent len i).val)
    (basis : ∀ z j, (π z (.inl j)).val=p.tag (if z then s.b₁ j else s.b₀ j))
    (cov : ∀ j : Fin es.length, (record len π j).slot<r → (record len π j).cut∈cuts r keys) :
    ∀ z j, scarce p s z j∈cuts r keys := by
  intro z i
  let tag := π z (.inl i)
  have ht := tag.isLt
  have hbit : z.toNat<2 := by cases z <;> decide
  let j : Fin es.length := ⟨2*tag.val+z.toNat,by omega⟩
  have zs : Cuts.side j=z := by
    unfold Cuts.side
    change decide ((2*tag.val+z.toNat)%2=1)=z
    cases z <;> simp
  have jt : permanent len j=tag := by
    apply Fin.ext
    change (2*tag.val+z.toNat)/2=tag.val
    omega
  have key : (record len π j).slot<r := by
    change WMI.PivotCache.Labels.slot ((π (Cuts.side j)).symm (permanent len j))<r
    rw [zs,jt]
    simp [tag,WMI.PivotCache.Labels.slot]
  have cx := cov j key
  change (2*WMI.GX.Net.Physical.Book.Link.Rank.rawAt es j+1)∈cuts r keys at cx
  rw [tape,zs,jt,basis z i] at cx
  exact cx

variable (hp : Prices c s x y Δ) (ht : p.Valid s x y) (hall : ∀ e, e∈xs)

omit [DecidableEq K] in
include hp ht in
theorem separator_arc {edge : WMI.GX.Dist.Edge (V E r)} {i : Bool} {g h : ℕ}
    (arc : Arc s x y edge) (tight : edge.len=0)
    (srcEq : p.node s edge.src=.source i g) (dstEq : p.node s edge.dst=.target i h) :
    ∃ side j, p.rank (.target i h)<scarce p s side j ∧ scarce p s side j≤p.rank (.source i g) := by
  have decrease := p.decrease hp ht arc tight
  rw [srcEq,dstEq] at decrease
  cases arc with
  | back e hm =>
    simp [WMI.GX.Net.back,Priority.node,hm] at srcEq
  | forward e hm =>
    simp [WMI.GX.Net.forward,Priority.node,hm] at srcEq
  | left e j hm nz =>
    have A : p.node s (false,s.b₀ j)=.source i g := srcEq
    rw [p.basic_left] at A
    have H : scarce p s false j=p.rank (.source i g) := by
      rw [← A];rfl
    exact ⟨false,j,by omega,by omega⟩
  | right e j hm nz =>
    have A : p.node s (true,s.b₁ j)=.target i h := dstEq
    rw [p.basic_right] at A
    have H : scarce p s true j=p.rank (.target i h)+1 := by
      rw [← A];rfl
    exact ⟨true,j,by omega,by omega⟩

theorem separator (i : Bool) (g h : ℕ)
    (adj : (p.freeze hp ht hall mask low).edge i g h=true) :
    ∃ side j, p.rank (.target i h)<scarce p s side j ∧ scarce p s side j≤p.rank (.source i g) := by
  have adj' := (Bool.and_eq_true _ _ |>.mp adj).1
  obtain ⟨e,H,T,F,L⟩ := (p.adj_iff hp ht hall mask low).mp adj'
  exact separator_arc hp ht H T F L

theorem high_silent (breaks : List ℕ)
    (coverage : ∀ side j, scarce p s side j ∈ breaks)
    (atom : ∀ b∈breaks, ¬(low<b ∧ b<top)) :
    Atom.Silent (p.freeze hp ht hall mask low) top := by
  intro i g lo hi
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro h mem
  change h∈(p.freeze hp ht hall mask low).row
    ((p.freeze hp ht hall mask low).cols.filter
      (fun v => decide (low≤p.rank v))) i g at mem
  obtain ⟨inCols,edge⟩ := ((p.freeze hp ht hall mask low).mem_row _ _ _ _).mp mem
  have tgt : low≤p.rank (.target i h) := of_decide_eq_true (List.mem_filter.mp inCols).2
  obtain ⟨z,j,L,H⟩ := separator hp ht hall i g h edge
  exact atom _ (coverage z j) ⟨by omega,by simpa only [Priority.freeze] using H.trans_lt hi⟩

theorem low_silent (breaks : List ℕ)
    (coverage : ∀ side j, scarce p s side j ∈ breaks)
    (atom : ∀ b∈breaks, ¬(0<b ∧ b<low)) :
    Atom.SilentBelow (p.freeze hp ht hall mask low) := by
  intro i g hi
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro h mem
  change h∈(p.freeze hp ht hall mask low).row (p.freeze hp ht hall mask low).cols i g at mem
  obtain ⟨_,edge⟩ := ((p.freeze hp ht hall mask low).mem_row _ _ _ _).mp mem
  obtain ⟨z,j,L,H⟩ := separator hp ht hall i g h edge
  exact atom _ (coverage z j) ⟨by omega,by simpa only [Priority.freeze] using H.trans_lt hi⟩

/-- Consecutive leaves of the executable complete dyadic tree use
successive directory cuts. The last leaf uses the global exclusive
top. Repeated zero-padding cuts make empty leaves, not extra edges. -/
def upperOf (breaks : List ℕ) (ceiling j : ℕ) :=
  (breaks[j+1]?).getD ceiling

theorem consecutive (breaks : List ℕ) (sorted : breaks.Pairwise (·≤·))
    (ceiling : ℕ)
    (j : Fin breaks.length) :
    ∀ u∈breaks, ¬(breaks[j.val]<u ∧ u<upperOf breaks ceiling j.val) := by
  intro u hu h
  obtain ⟨i,hI⟩ := List.mem_iff_getElem?.mp hu
  have hi : i<breaks.length := by
    by_contra! large
    rw [List.getElem?_eq_none large] at hI
    contradiction
  rw [List.getElem?_eq_getElem hi,Option.some.injEq] at hI
  subst u
  by_cases le : i≤j.val
  · have hlo : breaks[i]≤breaks[j.val] := by
      rcases lt_or_eq_of_le le with lt|eq
      · exact List.pairwise_iff_getElem.mp sorted i j.val hi j.isLt lt
      · subst i
        rfl
    exact (not_lt_of_ge hlo) h.1
  · have hNext : j.val+1<breaks.length := by omega
    have hhi : breaks[j.val+1]≤breaks[i] := by
      have hj : j.val + 1 ≤ i := by omega
      rcases lt_or_eq_of_le hj with lt|eq
      · exact List.pairwise_iff_getElem.mp sorted (j.val+1) i hNext hi lt
      · subst i
        rfl
    exact (not_lt_of_ge hhi) (by simpa [upperOf,List.getElem?_eq_getElem hNext] using h.2)

theorem directory_atom (breaks : List ℕ) (sorted : breaks.Pairwise (·≤·))
    (ceiling : ℕ)
    (j : Fin breaks.length) (coverage : ∀ side i, scarce p s side i∈breaks) :
    Atom.Silent (p.freeze hp ht hall mask breaks[j.val]) (upperOf breaks ceiling j.val) :=
  high_silent hp ht hall breaks coverage (consecutive breaks sorted ceiling j)

end WMI.Search.Cuts
