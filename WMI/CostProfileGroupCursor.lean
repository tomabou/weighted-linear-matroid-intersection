import WMI.CostProfileTileStitch

/-! Native packed-group cursor and final tail detection. Width is
computed from the remaining count, not provided by a caller certificate.
The callback reads the physical offset, width and active tail lanes. -/
namespace WMI.Cost.ProfileDriver.Groups
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b off rem cap total last L : ℕ} {s t : State b}

def choose : Cmd :=
  .seq (.op (.alu .lt 188 183 184))
    (.seq (.branch 188 (.op (.mov 181 183)) (.op (.mov 181 184)))
      (.seq (.op (.alu .eq 188 183 181))
        (.branch 188 (.op (.mov 182 186)) (.op (.mov 182 187)))))

def bump : List Op := [.alu .add 180 180 181,.alu .sub 183 183 181]
def body (callback : Cmd) := Cmd.seq choose (.seq callback (block bump))
def code (callback : Cmd) := Cmd.loop 183 (body callback)

structure Cursor (s : State b) (off rem cap total last L : ℕ) : Prop where
  offset : s.reg 180=word b off
  remains : s.reg 183=word b rem
  cap : s.reg 184=word b cap
  total : s.reg 185=word b total
  last : s.reg 186=word b last
  lanes : s.reg 187=word b L
  one : s.reg 189=word b 1

structure Setup (s : State b) (off rem cap total last L : ℕ) : Prop where
  cursor : Cursor s off rem cap total last L
  group : Tile.Group s off (min rem cap) (if rem≤cap then last else L)

def chosen (s t : State b) : Prop :=
  (∀ z : Reg, (z.val<181 ∨ 182<z.val) → z≠188 → t.reg z=s.reg z) ∧ t.mem=s.mem

theorem choose_exec (A : Cursor s off rem cap total last L)
    (hc : cap<2^b) (hr : rem<2^b) (hw : 1<2^b) :
    ∃ t ticks, Exec choose s ticks t ∧ ticks≤8 ∧ Setup t off rem cap total last L ∧ chosen s t := by
  let u := (Op.alu .lt 188 183 184).exec s
  have hu : u.reg 188=word b (if rem<cap then 1 else 0) := by
    change Bin.eval .lt (s.reg 183) (s.reg 184) = _
    rw [A.remains,A.cap,Bin.eval,word_exact hr,word_exact hc]
  have hv : ∃ v j, Exec (.branch 188 (.op (.mov 181 183)) (.op (.mov 181 184))) u j v ∧
      j≤3 ∧ v.reg 181=word b (min rem cap) ∧ chosen s v := by
    by_cases h : rem<cap
    · have hn := (hu.trans (congrArg (word b) (ite_eq_left h))) ▸ wNonzero hw (by decide)
      let v := (Op.mov 181 183).exec u
      refine ⟨v,3,.yes hn .op,by decide,?_,⟨?_,rfl⟩⟩
      · change s.reg 183 = _
        rw [A.remains,min_eq_left h.le]
      · intro z hz h188
        have h181 : z≠181 := fun eq => by rw [eq] at hz;omega
        simp [v,u,Op.exec,State.put,h181,h188]
    · have hz := hu.trans (congrArg (word b) (ite_eq_right h))
      let v := (Op.mov 181 184).exec u
      refine ⟨v,2,.no hz .op,by decide,?_,⟨?_,rfl⟩⟩
      · change s.reg 184 = _
        rw [A.cap,min_eq_right (by omega)]
      · intro z hz h188
        have h181 : z≠181 := fun eq => by rw [eq] at hz;omega
        simp [v,u,Op.exec,State.put,h181,h188]
  obtain ⟨v,j,hj,hJ,h181,hKeep⟩ := hv
  let w := (Op.alu .eq 188 183 181).exec v
  have win : w.reg 188=word b (if rem≤cap then 1 else 0) := by
    change Bin.eval .eq (v.reg 183) (v.reg 181) = _
    rw [hKeep.1 183 (by decide) (by decide),A.remains,h181,Bin.eval,
      word_exact hr,word_exact ((min_le_left _ _).trans_lt hr)]
    have E : rem=min rem cap ↔ rem≤cap := by omega
    simp only [E]
  have hx : ∃ t k, Exec (.branch 188 (.op (.mov 182 186)) (.op (.mov 182 187))) w k t ∧
      k≤3 ∧ t.reg 182=word b (if rem≤cap then last else L) ∧ t.reg 181=v.reg 181 ∧ chosen v t := by
    by_cases h : rem≤cap
    · have hn := (win.trans (congrArg (word b) (ite_eq_left h))) ▸ wNonzero hw (by decide)
      let t := (Op.mov 182 186).exec w
      refine ⟨t,3,.yes hn .op,by decide,?_,rfl,⟨?_,rfl⟩⟩
      · change v.reg 186 = _
        rw [hKeep.1 186 (by decide) (by decide),A.last,ite_eq_left h]
      · intro z hz h188
        have hz' : z≠182 := fun E => by rw [E] at hz;omega
        simp [t,w,Op.exec,State.put,hz',h188]
    · have hno := win.trans (congrArg (word b) (ite_eq_right h))
      let t := (Op.mov 182 187).exec w
      refine ⟨t,2,.no hno .op,by decide,?_,rfl,⟨?_,rfl⟩⟩
      · change v.reg 187 = _
        rw [hKeep.1 187 (by decide) (by decide),A.lanes,ite_eq_right h]
      · intro z hz h188
        have hz' : z≠182 := fun E => by rw [E] at hz;omega
        simp [t,w,Op.exec,State.put,hz',h188]
  obtain ⟨t,k,ht,hK,h182,hT,hxt⟩ := hx
  have stable : chosen s t :=
    ⟨fun z hz he => (hxt.1 z hz he).trans (hKeep.1 z hz he),hxt.2.trans hKeep.2⟩
  have R (z : Reg) (hz : z.val<181 ∨ 182<z.val) (hh : z≠188) : t.reg z=s.reg z :=
    stable.1 z hz hh
  have Q : Cursor t off rem cap total last L :=
    ⟨(R 180 (by decide) (by decide)).trans A.offset,(R 183 (by decide) (by decide)).trans A.remains,
     (R 184 (by decide) (by decide)).trans A.cap,(R 185 (by decide) (by decide)).trans A.total,
     (R 186 (by decide) (by decide)).trans A.last,(R 187 (by decide) (by decide)).trans A.lanes,
     (R 189 (by decide) (by decide)).trans A.one⟩
  exact ⟨t,_,.seq .op (.seq hj (.seq .op ht)),by omega,
    ⟨Q,⟨Q.offset,hT.trans h181,h182⟩⟩,stable⟩

theorem bump_cursor (A : Setup s off rem cap total last L) (hr : rem<2^b) :
    Cursor (execute bump s) (off+min rem cap) (rem-min rem cap) cap total last L := by
  refine ⟨?_,?_,A.cursor.cap,A.cursor.total,A.cursor.last,A.cursor.lanes,A.cursor.one⟩
  · change Bin.eval .add (s.reg 180) (s.reg 181)=_
    rw [A.cursor.offset,A.group.columns,wAdd]
  · change Bin.eval .sub (s.reg 183) (s.reg 181)=_
    rw [A.cursor.remains,A.group.columns,wSub hr (min_le_left _ _)]

end WMI.Cost.ProfileDriver.Groups

