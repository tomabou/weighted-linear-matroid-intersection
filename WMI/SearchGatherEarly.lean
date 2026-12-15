import WMI.SearchDualIDs
import WMI.SearchGatherHeader
import WMI.PivotCrossSpill

/-! # Physical slot lookup with one cached actual row count -/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b h e q a p k w d z n m : ℕ} {s t u : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {B : Panel b} {rows : Node → ℕ}
open WMI.PivotCache
variable {M : Meta} {vs : Seen}

def rowID (rows : Node → ℕ) (vs : Seen) (i : ℕ) :=
  if hi : i<vs.length then rows vs[i] else 0

def Stable (s t : State b) :=
  ∀ r ∈ CrossSpill.visible, r≠35 → t.reg r=s.reg r

theorem Stable.trans (h : Stable s t) (h' : Stable t u) : Stable s u :=
  fun r hr ne => (h' r hr ne).trans (h r hr ne)

theorem Stable.visible (h : Stable s t) (i : Reg)
    (ok : i=24 ∨ i=28 ∨ i=34 ∨ 87 ≤ i.val ∧ i.val ≤ 92 ∨ Trials.shield i) :
    t.reg i=s.reg i := by
  have one (lo : 87 ≤ i.val ∧ i.val ≤ 92) :
      i=87 ∨ i=88 ∨ i=89 ∨ i=90 ∨ i=91 ∨ i=92 := by
    have p : i.val=87 ∨ i.val=88 ∨ i.val=89 ∨ i.val=90 ∨ i.val=91 ∨ i.val=92 := by omega
    simpa only [Fin.ext_iff,show (87:Reg).val=87 by rfl,show (88:Reg).val=88 by rfl,
      show (89:Reg).val=89 by rfl,show (90:Reg).val=90 by rfl,
      show (91:Reg).val=91 by rfl,show (92:Reg).val=92 by rfl] using p
  rcases ok with rfl|rfl|rfl|m|m
  · exact h _ (by decide) (by decide)
  · exact h _ (by decide) (by decide)
  · exact h _ (by decide) (by decide)
  · rcases one m with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h _ (by decide) (by decide)
  · rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h _ (by decide) (by decide)

theorem stable_of (h : ∀ i : Reg, 20 ≤ i.val → i.val < 180 → i≠35 → t.reg i=s.reg i) :
    Stable s t := by
  intro i hi
  simp only [CrossSpill.visible,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact h _ (by decide) (by decide)

def early (side permute : Bool) :=
  Cmd.seq (block (bind side)) (.seq (Dual.IDs.code side permute) (.op (.mov 35 224)))

structure Chosen (s : State b) (M : Meta) (n : ℕ) (ids : ℕ → ℕ) : Prop where
  spill : s.reg 211=word b M.spill
  ptr : s.reg 223=word b M.line
  length : s.reg 224=word b n
  saved : s.reg 35=word b n
  index : IndexCopy.Index s M.line n ids

theorem lookup (data : Typed s q side M B) (tape : Dual.Tape s p q ys)
    (inverse : s.reg (Dual.IDs.inv side)=word b a)
    (width : 20<2^b) (room : p+2*ys.length≤M.line) (fit : M.line+(Dual.inputs side ys).length<2^b)
    (entry : ∀ v ∈ Dual.inputs side ys, QueryIDs.Slot permute s a M.remap M.line v (rows v)) :
    let vs := Dual.inputs side ys
    ∃ t k, Exec (early side permute) s k t ∧ k≤21*ys.length+17 ∧ Stable s t ∧
      Parser.Frame s t M.line vs.length ∧ Chosen t M vs.length (rowID rows vs) := by
  intro vs
  let v := execute (bind side) s
  obtain ⟨line,remap,spill,mem,fr⟩ := bind_ports data
  have inp : Dual.IDs.Args side permute v p a M.remap M.line ys rows := by
    have lt : M.line<2^b := by omega
    exact ⟨⟨written_same mem tape.data,by rw [fr _ (by decide),tape.length],
        by rw [fr _ (by decide),tape.count]⟩,
      tape.paired,(fr _ (by decide)).trans tape.source,
      (fr _ (by cases side <;> decide)).trans inverse,remap,line,width,
      fun u hu => (entry _ hu).keep lt le_rfl (fun i _ => congrFun mem i),room,fit⟩
  obtain ⟨t,k,run,price,written,frame,size,base⟩ := Dual.IDs.exec inp
  have count : t.reg 224=word b vs.length := by rw [←size,word_round]
  have same : Stable s t := by
    apply stable_of
    intro i lo hi ne
    exact (Dual.IDs.preserve run (.inr ⟨lo,by rintro rfl;revert hi;decide⟩)).trans
      (fr _ (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
                exact ⟨by rintro rfl;revert hi;decide,ne,by rintro rfl;revert hi;decide⟩))
  refine ⟨_,_,.seq (block_exec _ s) (.seq run .op),?_,
    fun i hi ne => (State.put_ne _ _ ne).trans (same _ hi ne),
    fun z hz => (frame z hz).trans (congrFun mem z),
    ⟨(Dual.IDs.preserve run (by decide)).trans spill,base,count,count,?_⟩⟩
  · change 9+(k+1)≤_
    omega
  intro i hi
  have eq := QueryIDs.cell written i (by rw [List.length_map];exact hi)
  rw [List.getElem_map] at eq
  rw [rowID,dite_eq_left hi]
  exact eq

end WMI.Search.Gather
