import WMI.GXRankSorted
import WMI.GXTransfer

/-! Use the native bounded-key sorter on the current post-edit endpoint
keys, without writing old distance cells or renumbering the priorities.
Unlike normalization, the sparse basis cuts need the original priority
values; the output here is just the sorted physical record IDs. -/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix
variable {b p a k : ℕ} {s t : State b} {es : List Adjust.Entry}

def cutCode := Cmd.seq (block save) (.seq sortCode (block restore))

def cutTicks (n : ℕ) := 13+(sortTicks n+13)

private def snapshot (s : State b) (a : ℕ) (es : List Adjust.Entry) : List Adjust.Entry :=
  List.ofFn fun j : Fin es.length =>
    {es[j] with dist := (s.mem (word b (a+4*j.val+2))).val}

private theorem snapshot_length (s : State b) (a : ℕ) (es : List Adjust.Entry) :
    (snapshot s a es).length=es.length := by simp [snapshot]

private theorem raw_snapshot (s : State b) (a : ℕ) (es : List Adjust.Entry)
    (j : Fin (snapshot s a es).length) :
    rawAt (snapshot s a es) j=rawAt es ((finCongr (snapshot_length s a es)) j) := by
  unfold rawAt
  change (List.ofFn (fun i : Fin es.length => {es[i] with dist :=
    (s.mem (word b (a+4*i.val+2))).val}))[j.val].key.t = _
  rw [List.getElem_ofFn]
  rfl

private theorem snapshot_tape (h : Emit.Old s a es) : Adjust.Tape s a (snapshot s a es) := by
  apply build_tape
  intro j
  let i : Fin es.length := (finCongr (snapshot_length s a es)) j
  have hd := h i.val es[i] (List.getElem?_eq_getElem i.isLt)
  change Adjust.At s (a+4*i.val) ((List.ofFn (fun u : Fin es.length =>
    {es[u] with dist := (s.mem (word b (a+4*u.val+2))).val}))[j.val])
  rw [List.getElem_ofFn]
  exact ⟨hd.1,hd.2.1,rfl,hd.2.2⟩

private theorem cutSaved (e : Exec sortCode (execute save s) k t) (j : Reg) (hj : Active j) :
    (execute restore t).reg j=s.reg j := by
  have backup (u : Reg) (hu : u.val≤12) : t.reg u=(execute save s).reg u :=
    frame e sort_ok _ (by simp only [clobber,decide_eq_false_iff_not];omega)
  by_cases ht : j=139 ∨ j=140 ∨ j=141 ∨ j=142 ∨ j=143 ∨ j=144 ∨ j=145 ∨ j=146 ∨ j=147 ∨
      j=152 ∨ j=188 ∨ j=190 ∨ j=201
  · rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact backup 0 (by decide)
    · exact backup 1 (by decide)
    · exact backup 2 (by decide)
    · exact backup 3 (by decide)
    · exact backup 4 (by decide)
    · exact backup 5 (by decide)
    · exact backup 6 (by decide)
    · exact backup 7 (by decide)
    · exact backup 8 (by decide)
    · exact backup 9 (by decide)
    · exact backup 10 (by decide)
    · exact backup 11 (by decide)
    · exact backup 12 (by decide)
  unfold Active at hj
  simp only [Fin.ext_iff] at ht
  have clear : clobber j = false := by
    simp only [clobber,decide_eq_false_iff_not]
    omega
  have pre : (execute save s).reg j=s.reg j :=
    frame (block_exec _ _) (f:=fun d => decide (d.val≤12)) (by decide) j
      (by simp only [decide_eq_false_iff_not];omega)
  have post : (execute restore t).reg j=t.reg j :=
    frame (block_exec _ _) (f:=clobber) (by decide) j clear
  exact post.trans ((frame e sort_ok j clear).trans pre)

theorem cut_execution (room : Bounds b a p es.length) (small : Small es)
    (old : Emit.Old s a es) (keys : s.reg 240=word b a)
    (count : s.reg 241=word b es.length) (loc : s.reg 242=word b p) :
    ∃ t, Exec cutCode s (cutTicks es.length) t ∧ ByPriority t p es ∧
      Emit.Old t a es ∧ (∀ j, Active j → t.reg j=s.reg j) ∧
      ∀ x : Word b, x.val<p ∨ last p es.length≤x.val → t.mem x=s.mem x := by
  let u := execute save s
  let ds := snapshot s a es
  have dl : ds.length=es.length := snapshot_length _ _ _
  have hsmall : Small ds := by
    intro j
    rw [raw_snapshot]
    exact (small _).trans_le (by simp only [dl,le_refl])
  have lo : a+4*es.length<2^b := room.above.trans_lt (by have := room.cells;omega)
  have hr : Bounds b a p ds.length := by rwa [dl]
  have tp : Adjust.Tape u a ds := tape_below (snapshot_tape old) (by rwa [dl]) (fun _ _ => rfl)
  obtain ⟨v,o,ev,O,_,_,fr⟩ := sort hr tp keys (by rwa [dl]) loc hsmall
  let t := execute restore v
  let cast : Fin ds.length ≃ Fin es.length := finCongr dl
  let ord := (cast.symm.trans o).trans cast
  have hsort : Monotone (rawAt es ∘ ord) := by
    intro i j h
    have H := O.sorted (show cast.symm i≤cast.symm j from h)
    change rawAt (snapshot s a es) (o (cast.symm i)) ≤
      rawAt (snapshot s a es) (o (cast.symm j)) at H
    rw [raw_snapshot,raw_snapshot] at H
    exact H
  have hframe (x : Word b) (hx : x.val<p ∨ last p es.length≤x.val) : t.mem x=s.mem x := by
    change v.mem x=u.mem x
    exact fr x (by rwa [dl])
  refine ⟨t,?_,⟨ord,hsort,?_⟩,old.keep lo (fun x _ h => hframe x (.inl (h.trans_le room.above))),
    cutSaved ev,hframe⟩
  · unfold cutTicks
    rw [←dl]
    exact .seq (block_exec _ _) (.seq ev (block_exec _ _))
  · intro j
    exact O.data (cast.symm j)

end WMI.GX.Net.Physical.Book.Link.Rank
