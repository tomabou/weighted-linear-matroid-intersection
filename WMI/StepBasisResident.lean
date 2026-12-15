import WMI.StepBasisInstall
import WMI.GXRankResult
import WMI.GXEditIndex

/-! Read Step-basis keys directly out of the actual normalized paired
record image. The rank/role map is tied to the native label tape and the
same endpoint keys produced by repricing. -/
namespace WMI.StepTranspose.BasisInstall
open WMI.RAM WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link WMI.PivotCache
variable {E K : Type} [Field K] {r b n f iv a : ℕ} {s : State b}

def rankBase (a : ℕ) (side : Bool) := a+1+4*side.toNat

theorem resident {pr : Priority E r} {ls : List E} {X Y : Labels E r} {dist : V E r → ℕ}
    (ord : Edit.Aligned pr ls) (cover : ∀ j, j∈ls) (out : Output pr ls X Y dist s a)
    (P : Fin r ⊕ Fin n ≃ Fin (r+n)) (I : PivotCache.Labels.Image s f iv P)
    (side : Bool) (basis : Fin r→E⊕Fin r)
    (tags : ∀ j, pr.tag (basis j)=(P (.inl j)).val) :
    BasisOrder.Input s f (rankBase a side) (pr.tag ∘ basis) (pr.t side ∘ pr.tag ∘ basis) := by
  constructor
  · intro j
    rw [Function.comp_apply,tags]
    exact I.fwd (.inl j)
  · intro j
    let v : V E r := (side,basis j)
    let k := Edit.recordId side (pr.tag (basis j))
    let words := (ordered pr ls).map (record pr X Y (fun _ => false) dist)
    have hval : words[k]?=some (record pr X Y (fun _ => false) dist v) := by
      unfold words
      rw [List.getElem?_map,ord.exists_at cover v,Option.map_some]
    have hk : k<words.length := (List.getElem?_eq_some_iff.mp hval).choose
    have read := Rank.tape_at out ⟨k,hk⟩
    have rid : words[k]=record pr X Y (fun _ => false) dist v :=
      Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hval)
    change Adjust.At s (a+4*k) words[k] at read
    rw [rid] at read
    have prio := read.priority
    change (s.mem (word b (a+4*k+1))).val=pr.t side (pr.tag (basis j)) at prio
    have eq : a+4*k+1=rankBase a side+8*(pr.tag (basis j)) := by
      unfold k Edit.recordId rankBase
      omega
    rw [eq] at prio
    exact (word_round _).symm.trans (congrArg (word b) prio)

theorem tags_injective {pr : Priority E r} (P : Fin r ⊕ Fin n ≃ Fin (r+n))
    (basis : Fin r→E⊕Fin r)
    (tags : ∀ j, pr.tag (basis j)=(P (.inl j)).val) :
    Function.Injective (pr.tag ∘ basis) := by
  intro j k h
  change pr.tag (basis j)=pr.tag (basis k) at h
  rw [tags,tags] at h
  exact Sum.inl.inj (P.injective (Fin.ext h))

end WMI.StepTranspose.BasisInstall
