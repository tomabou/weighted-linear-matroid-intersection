import WMI.SearchCutoffFromRank

/-! A single native call ranks the current endpoint keys and emits the
physical cutoff directory, preserving all words outside the two
disjoint work intervals. Executed with caller-selected inverse bases. -/
namespace WMI.Search.Cuts.FromRank
open WMI.RAM WMI.Packed.Rows WMI.Packed.Walk WMI.PivotCache
open WMI.GX.Net.Physical.Book.Link
variable {b a p u v f g d r n q w : ℕ} {s t : State b} {es : List WMI.Adjust.Entry}

structure Header (s : State b) (a p n u v r d q w : ℕ) : Prop where
  keys : s.reg 240=word b a
  count : s.reg 241=word b n
  sorted : s.reg 242=word b p
  left : s.reg 243=word b u
  right : s.reg 244=word b v
  rows : s.reg 245=word b r
  output : s.reg 246=word b d
  headers : s.reg 247=word b q
  stride : s.reg 248=word b w

def install : List Op :=
  [.mov 60 242,.mov 61 241,.lit 62 1,.alu .add 62 240 62,.mov 63 243,.mov 64 244,
    .mov 65 245,.mov 66 246,.mov 67 247,.mov 68 248]
def code := Cmd.seq Rank.cutCode (.seq (block install) algorithm)

theorem Header.prepare (H : Header s a p n u v r d q w) :
    Args (execute install s) p n (a+1) u v r d q w := by
  refine ⟨H.sorted,H.count,?_,H.left,H.right,H.rows,H.output,H.headers,H.stride⟩
  change Bin.eval .add (s.reg 240) (word b 1)=_
  rw [H.keys,wAdd]

theorem Header.pass (H : Header s a p n u v r d q w)
    (safe : ∀ j, Rank.Active j → t.reg j=s.reg j) : Header t a p n u v r d q w :=
  ⟨(safe _ (by unfold Rank.Active; decide)).trans H.keys,(safe _ (by unfold Rank.Active; decide)).trans H.count,
    (safe _ (by unfold Rank.Active; decide)).trans H.sorted,(safe _ (by unfold Rank.Active; decide)).trans H.left,
    (safe _ (by unfold Rank.Active; decide)).trans H.right,(safe _ (by unfold Rank.Active; decide)).trans H.rows,
    (safe _ (by unfold Rank.Active; decide)).trans H.output,(safe _ (by unfold Rank.Active; decide)).trans H.headers,
    (safe _ (by unfold Rank.Active; decide)).trans H.stride⟩

private theorem keepImage {π : Fin r ⊕ Fin n ≃ Fin (r+n)}
    (X : Labels.Image s f u π) (low : u+(r+n)≤p) (fit : p<2^b)
    (mem : ∀ x : Word b, x.val<p → t.mem x=s.mem x) : Labels.Image t f u π := by
  refine ⟨X.bound,fun i => ?_,fun i => ?_⟩
  · have hi := Labels.slot_lt i
    have hf := X.bound.lo
    rw [mem _ (by rw [word_exact (by omega)];omega)]
    exact X.fwd i
  · have hi := (π i).isLt
    rw [mem _ (by rw [word_exact (by omega)];omega)]
    exact X.inv i

theorem execution (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (hdr : Header s a p es.length u v r d q w) (room : Rank.Bounds b a p es.length)
    (small : Rank.Small es) (old : Emit.Old s a es)
    (left : Labels.Image s f u (π false)) (right : Labels.Image s g v (π true))
    (hL : u+(r+n)≤p) (hR : v+(r+n)≤p) (dist : Rank.last p es.length≤d)
    (hr : 0<r) (fit : d+2*total r<2^b) :
    ∃ t k xs, Exec code s k t ∧ k≤Rank.cutTicks es.length+10+work r es.length ∧
      xs.length=es.length ∧ (selected r xs).length=r*2 ∧ (cuts r xs).Pairwise (·≤·) ∧
      (∀ j : Fin es.length, (record len π j).slot<r → (record len π j).cut∈cuts r xs) ∧
      t.reg 52=word b (total r) ∧ Image t d q w (cuts r xs) ∧
      (∀ j : Reg, Rank.Active j → 79<j.val → t.reg j=s.reg j) ∧
      (∀ x : Word b, (x.val<p ∨ Rank.last p es.length≤x.val) →
        (x.val<d ∨ d+2*total r≤x.val) → t.mem x=s.mem x) := by
  obtain ⟨y,E,Y,O,R,M⟩ := Rank.cut_execution room small old hdr.keys hdr.count hdr.sorted
  have c := room.cells
  have e : Rank.last p es.length=p+es.length+es.length+WMI.Cost.Radix.base es.length+es.length := rfl
  have lo : p<2^b := by omega
  have invL := keepImage left hL lo (fun x h => M x (.inl h))
  have invR := keepImage right hR lo (fun x h => M x (.inl h))
  obtain ⟨xs,L,I,Q,S,coverage⟩ := indexed_with_coverage (d:=d) len π O Y invL invR
    (by omega) (by have := room.above;omega) (by omega) (by omega) (by omega)
  let z := execute install y
  have ini : Args z p xs.length (a+1) u v r d q w := by
    rw [L]
    exact (hdr.pass R).prepare
  have src : Input z p (a+1) u v d xs :=
    I.keep (le_refl _) (by omega) (fun _ _ => rfl)
  obtain ⟨t,k,T,P,C,F,H⟩ := Cuts.run ini src Q hr (by omega) fit
  refine ⟨t,_,xs,.seq E (.seq (block_exec _ _) T),?_,L,Q,S,coverage,C,H,?_,?_⟩
  · have h : install.length=10 := rfl
    rw [L] at P
    omega
  · intro j hj large
    rw [Cuts.saved T j (.inr large),
      WMI.Packed.Rows.saved (block_exec install y) j (by
        have ne (i : Reg) (hi : i.val≤68) : j≠i := by rintro rfl;omega
        simp [install,block,saves,silent,ne 60 (by decide),ne 61 (by decide),
          ne 62 (by decide),ne 63 (by decide),ne 64 (by decide),ne 65 (by decide),
          ne 66 (by decide),ne 67 (by decide),ne 68 (by decide)])]
    exact R j hj
  · intro x hs hd
    exact (F x hd).trans (M x hs)

end WMI.Search.Cuts.FromRank
