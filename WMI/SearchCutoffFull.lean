import WMI.SearchCutoffFromRankExec
import Mathlib.Data.List.FinRange

/-! Both directions of the actual raw-key provenance. -/
namespace WMI.Search.Cuts
open WMI.RAM
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache
variable {b a p u v f g d r n : ℕ} {s : State b} {es : List WMI.Adjust.Entry}

theorem indexed_full (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (old : Emit.Old s a es) (perm : Rank.ByPriority s p es)
    (left : Labels.Image s f u (π false)) (right : Labels.Image s g v (π true))
    (hSort : p+es.length≤d) (hTape : a+4*es.length≤d)
    (hL : u+r+n≤d) (hR : v+r+n≤d) (hd : d<2^b) :
    ∃ xs : List Key, xs.length=es.length ∧ Input s p (a+1) u v d xs ∧
      (selected r xs).length=r*2 ∧ (cuts r xs).Pairwise (·≤·) ∧
      (∀ j : Fin es.length, (record len π j).slot<r → (record len π j).cut∈cuts r xs) ∧
      (∀ a ∈ xs, ∃ j : Fin es.length, a=record len π j) ∧ xs.Perm (List.ofFn (record len π)) := by
  obtain ⟨ord,rank,ordMem⟩ := perm
  let keys := record len π ∘ ord
  let xs := List.ofFn keys
  have size : xs.length=es.length := List.length_ofFn
  refine ⟨xs,size,input_of_index xs ?_,exact_size ((rec_injective len π).comp ord.injective) ?_,
    ordered rank,?_,?_,ord.ofFn_comp_perm _⟩
  · intro i
    let z := (finCongr size) i
    have eq : xs[i]=keys z := by
      change (List.ofFn keys)[i.val]=_
      rw [List.getElem_ofFn]
      rfl
    rw [eq]
    let j := ord z
    let key := record len π j
    change Source s (p+z.val) (a+1) u v d key
    have ix : key.idx=j.val := rec_idx len π j
    have hkey := old j.val es[j] (List.getElem?_eq_getElem j.isLt)
    have inv : s.mem (word b (key.inverse u v+key.tag))=word b key.slot := by
      let x := (π key.side).symm (permanent len j)
      have eq : π key.side x=permanent len j := Equiv.apply_symm_apply _ _
      change s.mem (word b ((if key.side then v else u)+(permanent len j).val))=word b (Labels.slot x)
      cases hSide : key.side
      · have hh := left.inv (show Fin r ⊕ Fin n from x)
        have hh' : π false x=permanent len j := by simpa only [hSide] using eq
        rw [hh'] at hh
        exact hh
      · have hh := right.inv (show Fin r ⊕ Fin n from x)
        have hh' : π true x=permanent len j := by simpa only [hSide] using eq
        rw [hh'] at hh
        exact hh
    have ht : key.tag<r+n := (permanent len j).isLt
    refine ⟨?_,?_,inv,by have := z.isLt;omega,by have := j.isLt;omega,?_,?_⟩
    · rw [ix]
      exact ordMem z
    · rw [ix,show a+1+4*j.val=a+4*j.val+1 by omega]
      change s.mem (word b (a+4*j.val+1))=word b es[j].key.t
      rw [← hkey.2.1,word_round]
    · unfold Key.inverse
      split <;> omega
    · have := Labels.slot_lt ((π key.side).symm (permanent len j))
      exact this.trans (by omega)
  · intro z i
    obtain ⟨j,hj⟩ := rec_cover len π z i
    exact ⟨ord.symm j,by simpa [keys] using hj⟩
  · intro j h
    have h' : (keys (ord.symm j)).slot<r := by simpa [keys] using h
    simpa [xs,keys] using covers (r:=r) (records:=keys) (ord.symm j) h'

  · intro a ha
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    exact ⟨ord i,hi.symm⟩

end WMI.Search.Cuts

namespace WMI.Search.Cuts.FromRank
open WMI.RAM WMI.Packed.Rows WMI.Packed.Walk WMI.PivotCache
open WMI.GX.Net.Physical.Book.Link
variable {b a p u v f g d r n q w : ℕ} {s t : State b} {es : List WMI.Adjust.Entry}

private theorem keepFullImage {π : Fin r ⊕ Fin n ≃ Fin (r+n)}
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

theorem execution_full (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (hdr : Header s a p es.length u v r d q w) (room : Rank.Bounds b a p es.length)
    (small : Rank.Small es) (old : Emit.Old s a es)
    (left : Labels.Image s f u (π false)) (right : Labels.Image s g v (π true))
    (hL : u+(r+n)≤p) (hR : v+(r+n)≤p) (dist : Rank.last p es.length≤d)
    (hr : 0<r) (fit : d+2*total r<2^b) :
    ∃ t k xs, Exec code s k t ∧ k≤Rank.cutTicks es.length+10+work r es.length ∧
      xs.length=es.length ∧ (selected r xs).length=r*2 ∧ (cuts r xs).Pairwise (·≤·) ∧
      (∀ j : Fin es.length, (record len π j).slot<r → (record len π j).cut∈cuts r xs) ∧
      (∀ a ∈ xs, ∃ j : Fin es.length, a=record len π j) ∧
      xs.Perm (List.ofFn (record len π)) ∧ Rank.ByPriority t p es ∧ t.reg 52=word b (total r) ∧ Image t d q w (cuts r xs) ∧
      (∀ j : Reg, Rank.Active j → 79<j.val → t.reg j=s.reg j) ∧
      (∀ x : Word b, (x.val<p ∨ Rank.last p es.length≤x.val) →
        (x.val<d ∨ d+2*total r≤x.val) → t.mem x=s.mem x) := by
  obtain ⟨y,E,Y,O,R,M⟩ := Rank.cut_execution room small old hdr.keys hdr.count hdr.sorted
  have c := room.cells
  have e : Rank.last p es.length=p+es.length+es.length+WMI.Cost.Radix.base es.length+es.length := rfl
  have lo : p<2^b := by omega
  have invL := keepFullImage left hL lo (fun x h => M x (.inl h))
  have invR := keepFullImage right hR lo (fun x h => M x (.inl h))
  obtain ⟨xs,L,I,Q,S,coverage,all,permKeys⟩ := indexed_full (d:=d) len π O Y invL invR
    (by omega) (by have := room.above;omega) (by omega) (by omega) (by omega)
  let z := execute install y
  have ini : Args z p xs.length (a+1) u v r d q w := by
    rw [L]
    exact (hdr.pass R).prepare
  have src : Input z p (a+1) u v d xs :=
    I.keep (le_refl _) (by omega) (fun _ _ => rfl)
  obtain ⟨t,k,T,P,C,F,H⟩ := Cuts.run ini src Q hr (by omega) fit
  have sorted : Rank.ByPriority t p es := by
    obtain ⟨ord,Hsorted,ordMem⟩ := Y
    refine ⟨ord,Hsorted,?_⟩
    intro i
    rw [F _ (.inl (by rw [word_exact (by omega)];omega))]
    exact ordMem i
  refine ⟨t,_,xs,.seq E (.seq (block_exec _ _) T),?_,L,Q,S,coverage,all,permKeys,sorted,C,H,?_,?_⟩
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

