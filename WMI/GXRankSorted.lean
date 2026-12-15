import WMI.GXRankCode

/-!
# A second output of the normalization call: the sorted record indices

All records with equal priority stay tied. Consumers may enumerate the
indices directly at the workspace base, without decoding or resorting
the signed record tape. This is a property of the same execution, not
a second invocation of the sorter.
-/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix

variable {b a p k n : ℕ} {s t : State b} {es : List Adjust.Entry}

def ByPriority (s : State b) (p : ℕ) (es : List Adjust.Entry) :=
  ∃ ord : Equiv.Perm (Fin es.length), Monotone (rawAt es ∘ ord) ∧
    ∀ j : Fin es.length, s.mem (word b (p+j.val)) = word b (ord j).val

theorem sorted_normal {ord : Equiv.Perm (Fin es.length)}
    (h : ListOrder s p es ord)
    (fr : ∀ j : Fin es.length, t.mem (word b (p+j.val)) = s.mem (word b (p+j.val))) :
    ByPriority t p (es.map (normalize (levels es))) := by
  let e : Fin (es.map (normalize (levels es))).length ≃ Fin es.length :=
    finCongr (by rw [List.length_map])
  let f := (e.trans ord).trans e.symm
  have eq (j : Fin (es.map (normalize (levels es))).length) :
      rawAt (es.map (normalize (levels es))) j = compress (levels es) (rawAt es (e j)) := by
    simp only [rawAt,Fin.getElem_fin,List.getElem_map];rfl
  refine ⟨f,?_,?_⟩
  · intro i j hij
    simp only [Function.comp_apply,eq,f,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact compress_mono _ (h.sorted (show e i ≤ e j from hij))
  · intro j
    exact (fr (e j)).trans (h.data (e j))

theorem byPriority (room : Bounds b a p es.length) (small : Small es) (tape : Adjust.Tape s a es)
    (keys : s.reg 240 = word b a) (count : s.reg 241 = word b es.length)
    (loc : s.reg 242 = word b p) (exec : Exec program s k t) :
    ByPriority t p (es.map (normalize (levels es))) := by
  have tp := tape_below (t:=execute save s) tape
    (room.above.trans_lt (by have := room.cells;omega)) (fun _ _ => rfl)
  obtain ⟨u,ord,eu,h,tu,aux,_⟩ := sort room tp keys count loc small
  obtain ⟨v,ev,_,fr⟩ := scan room small tu h
    ((frame eu sort_ok 240 (by decide)).trans keys)
    ((frame eu sort_ok 241 (by decide)).trans count)
    ((frame eu sort_ok 242 (by decide)).trans loc) aux
  have e : Exec program s _ (execute restore v) :=
    .seq (block_exec _ _) (.seq (.seq eu ev) (block_exec _ _))
  cases end_unique e exec
  apply sorted_normal h
  intro j
  have := room.cells
  have := j.isLt
  exact fr _ (.inr (by rw [word_exact (by omega)];exact room.above.trans (Nat.le_add_right _ _)))

end WMI.GX.Net.Physical.Book.Link.Rank
