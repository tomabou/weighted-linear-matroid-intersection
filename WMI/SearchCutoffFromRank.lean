import WMI.SearchCutoffSize
import WMI.GXRankCutBridge
import WMI.PivotLabels

/-! Parse the cutoff directory straight from the genuinely sorted raw
priorities and the two physical inverse slot maps. Both orientations
are visited once for each permanent tag; no list of eligible separators
is an input to the machine. -/
namespace WMI.Search.Cuts
open WMI.RAM
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache
variable {b a p u v f g d r n : ℕ} {s : State b} {es : List WMI.Adjust.Entry}

def side {k : ℕ} (i : Fin k) : Bool := decide (i.val%2=1)

theorem side_value {k : ℕ} (i : Fin k) : (side i).toNat=i.val%2 := by
  unfold side
  have := Nat.mod_lt i.val (by decide : 0<2)
  by_cases h : i.val%2=1
  · simp [h]
  · simp [h];omega

def permanent (len : es.length=2*(r+n)) (j : Fin es.length) : Fin (r+n) :=
  ⟨j.val/2, by have := j.isLt;omega⟩

def record (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (j : Fin es.length) : Key :=
  ⟨side j,(permanent len j).val,Rank.rawAt es j,Labels.slot ((π (side j)).symm (permanent len j))⟩

theorem rec_idx (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (j : Fin es.length) : (record len π j).idx=j.val := by
  change 2*(j.val/2)+(side j).toNat=j.val
  rw [side_value]
  exact Nat.div_add_mod j.val 2

theorem rec_injective (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n)) :
    Function.Injective (pair ∘ record len π) := by
  intro i j eq
  have sides : side i=side j := congrArg Prod.fst eq
  have slotEq := congrArg Prod.snd eq
  change Labels.slot ((π (side i)).symm (permanent len i)) =
    Labels.slot ((π (side j)).symm (permanent len j)) at slotEq
  rw [sides] at slotEq
  have tag := (π (side j)).symm.injective (Labels.slot_inj slotEq)
  apply Fin.ext
  rw [←rec_idx len π i,←rec_idx len π j]
  change 2*(permanent len i).val+(side i).toNat=2*(permanent len j).val+(side j).toNat
  rw [sides,tag]

theorem rec_cover (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (z : Bool) (i : Fin r) : ∃ j, pair (record len π j)=(z,i.val) := by
  let tag := π z (.inl i)
  have ht := tag.isLt
  have hbit : z.toNat<2 := by cases z <;> decide
  let j : Fin es.length := ⟨2*tag.val+z.toNat,by omega⟩
  have zs : side j=z := by
    unfold side
    change decide ((2*tag.val+z.toNat)%2=1)=z
    cases z <;> simp
  have jt : permanent len j=tag := by
    apply Fin.ext
    change (2*tag.val+z.toNat)/2=tag.val
    omega
  refine ⟨j,?_⟩
  change (side j,Labels.slot ((π (side j)).symm (permanent len j)))=(z,i.val)
  rw [zs,jt]
  simp [tag,Labels.slot]

theorem input_of_index (xs : List Key)
    (H : ∀ i : Fin xs.length, Source s (p+i.val) a u v d xs[i]) :
    Input s p a u v d xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨H ⟨0,Nat.succ_pos _⟩,ih ?_⟩
    intro i
    have h := H ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩
    change Source s (p+(i.val+1)) a u v d xs[i] at h
    rwa [show p+(i.val+1)=p+1+i.val by omega] at h

theorem indexed_with_coverage (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (old : Emit.Old s a es) (perm : Rank.ByPriority s p es)
    (left : Labels.Image s f u (π false)) (right : Labels.Image s g v (π true))
    (hSort : p+es.length≤d) (hTape : a+4*es.length≤d)
    (hL : u+r+n≤d) (hR : v+r+n≤d) (hd : d<2^b) :
    ∃ xs : List Key, xs.length=es.length ∧ Input s p (a+1) u v d xs ∧
      (selected r xs).length=r*2 ∧ (cuts r xs).Pairwise (·≤·) ∧
      (∀ j : Fin es.length, (record len π j).slot<r → (record len π j).cut∈cuts r xs) := by
  obtain ⟨ord,rank,ordMem⟩ := perm
  let keys := record len π ∘ ord
  let xs := List.ofFn keys
  have size : xs.length=es.length := List.length_ofFn
  refine ⟨xs,size,input_of_index xs ?_,exact_size ((rec_injective len π).comp ord.injective) ?_,
    ordered rank,?_⟩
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

theorem indexed_source (len : es.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (old : Emit.Old s a es) (perm : Rank.ByPriority s p es)
    (left : Labels.Image s f u (π false)) (right : Labels.Image s g v (π true))
    (hSort : p+es.length≤d) (hTape : a+4*es.length≤d)
    (hL : u+r+n≤d) (hR : v+r+n≤d) (hd : d<2^b) :
    ∃ xs : List Key, xs.length=es.length ∧ Input s p (a+1) u v d xs ∧
      (selected r xs).length=r*2 ∧ (cuts r xs).Pairwise (·≤·) := by
  obtain ⟨xs,L,I,C,S,_⟩ := indexed_with_coverage len π old perm left right hSort hTape hL hR hd
  exact ⟨xs,L,I,C,S⟩

end WMI.Search.Cuts
