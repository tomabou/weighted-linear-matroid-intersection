import WMI.StepColumnRank

/-! # Recover column rank keys from the real repriced record tape
No supplied list of sorted permanent IDs, and no separate synthetic packet
matrix. A side reads the priority word in each actual endpoint record. -/
namespace WMI.StepTranspose.ColumnRank
open WMI.RAM WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link WMI.PivotCache
variable {E : Type} {r b n a : ℕ} {s : State b}

def ranks (pr : Priority E r) (side : Bool) (n : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin n => pr.t side j.val)

theorem ranks_length (pr : Priority E r) (side : Bool) (n : ℕ) :
    (ranks pr side n).length=n := by simp [ranks]

theorem resident {pr : Priority E r} {ls : List E} {X Y : Labels E r} {dist : V E r → ℕ}
    (ord : Edit.Aligned pr ls) (cover : ∀ j, j∈ls) (out : Output pr ls X Y dist s a)
    (P : (E ⊕ Fin r) ≃ Fin n) (tags : ∀ j, pr.tag j=(P j).val)
    (bound : ∀ i j, pr.t i (pr.tag j)≤2*n) (side : Bool) :
    Input s (BasisInstall.rankBase a side) (2*(ranks pr side n).length) (ranks pr side n) := by
  intro _j
  let j : Fin n := ⟨_j.val,by have := _j.isLt;simpa only [ranks_length] using this⟩
  let v : V E r := (side,P.symm j)
  let k := Edit.recordId side j.val
  let words := (ordered pr ls).map (record pr X Y (fun _ => false) dist)
  have tg : pr.tag (P.symm j)=j.val := by rw [tags,Equiv.apply_symm_apply]
  have hval : words[k]?=some (record pr X Y (fun _ => false) dist v) := by
    have h := ord.exists_at cover v
    change (ordered pr ls)[Edit.recordId side (pr.tag (P.symm j))]?=some v at h
    rw [tg] at h
    unfold words
    rw [List.getElem?_map,h,Option.map_some]
  have hk : k<words.length := (List.getElem?_eq_some_iff.mp hval).choose
  have rd := Rank.tape_at out ⟨k,hk⟩
  have rid : words[k]=record pr X Y (fun _ => false) dist v :=
    Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hval)
  change Adjust.At s (a+4*k) words[k] at rd
  rw [rid] at rd
  have prio := rd.priority
  change (s.mem (word b (a+4*k+1))).val=pr.t side (pr.tag (P.symm j)) at prio
  have eq : a+4*k+1=BasisInstall.rankBase a side+8*j.val := by
    unfold k Edit.recordId BasisInstall.rankBase
    omega
  rw [tg,eq] at prio
  have rj : (ranks pr side n)[_j]=pr.t side j.val := by
    change (List.ofFn (fun k : Fin n => pr.t side k.val))[_j.val] = pr.t side j.val
    rw [List.getElem_ofFn]
  refine ⟨?_,?_⟩
  · rw [rj,ranks_length]
    simpa only [tg] using bound side (P.symm j)
  · rw [rj]
    exact (word_round _).symm.trans (congrArg (word b) prio)

theorem resident_next {pr : Priority E r} {ls : List E} {X Y : Labels E r} {dist d : V E r → ℕ}
    {top D : ℕ} (ord : Edit.Aligned (pr.next ls d top D) ls) (cover : ∀ j, j∈ls)
    (out : Output (pr.next ls d top D) ls X Y dist s a)
    (P : (E ⊕ Fin r) ≃ Fin n) (tags : ∀ j, pr.tag j=(P j).val)
    (sz : ls.length+r=n) (side : Bool) :
    Input s (BasisInstall.rankBase a side) (2*(ranks (pr.next ls d top D) side n).length)
      (ranks (pr.next ls d top D) side n) := by
  refine resident ord cover out P tags (fun i j => ?_) side
  have h := pr.compressed_top cover d top D i j
  rw [sz] at h
  exact h.le

end WMI.StepTranspose.ColumnRank
