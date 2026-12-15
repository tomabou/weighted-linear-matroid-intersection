import WMI.PivotPatchMeaning

/-!
# Replaying only the surviving memberships after the numerical pivot

The numerical command consumed the first queue and may have replaced
its stack by slot numbers.  We reconstruct the chronological raw stack
once more from the *same* live tape, directly behind it. Only the event
tape and the signed keys are read. No search, swap or matrix product is
rerun. Work is charged to the original live events.
-/
namespace WMI.PivotCache.Promote
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Search WMI.GX
open WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link

variable {E K F₀ F₁ : Type} [Field K] {b a r cap M p lo : ℕ} {s t : State b}
  {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {u z : Stage c F₀ F₁}
  {es : List Event} {f : V E r → Bool}
  [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]

def pointers : List Op :=
  [.mov 162 35,.mov 164 24,.alu .add 163 162 164,.alu .add 163 163 164]

def finish : List Op := [.lit 235 1,.alu .add 226 226 235]

def patch := Cmd.seq (block pointers) (.seq Parser.code (.seq code (block finish)))

omit [DecidableEq E] [DecidableEq F₀] [DecidableEq F₁] [DecidableEq K] in
private theorem input (tape : Parser.Tape s p es)
    (high : p+3*es.length<2^b) (hw : 11<2^b) (reg : s.reg 35=word b p)
    (len : (s.reg 24).val=es.length) :
    Parser.Input (execute pointers s) p (p+2*es.length) es := by
  let v := execute pointers s
  have cnt : s.reg 24 = word b es.length := by rw [←len,word_round]
  have out : v.reg 163 = word b (p+2*es.length) := by
    change Bin.eval .add (Bin.eval .add (s.reg 35) (s.reg 24)) (s.reg 24) = _
    rw [reg,cnt,wAdd,wAdd];congr 1;omega
  exact ⟨tape.frame (u:=p+2*es.length) (fun _ _ => rfl) le_rfl (by omega),reg,out,cnt,le_rfl,by omega,hw⟩

set_option maxHeartbeats 1500000 in
theorem replay (h : u.Commit z cap es) (hr : 0<r) (cur : u.q.Cursor lo)
    (align : Edit.Aligned u.p u.q.labels) (data : Edit.After u s a es f)
    (small : z.Small M) (fit : 2*(M+1)<2^b) (top : u.q.top+es.length+1<2^b)
    (hw : 11<2^b) (apart : a+8*(u.q.labels.length+r) ≤ p)
    (time : s.reg 226 = word b (u.q.top+es.length))
    (key : s.reg 230=word b a) (labels : s.reg 140=word b u.q.labels.length)
    (reg : s.reg 35=word b p) :
    let live := answer (u.liveEntry lo).tape
    Parser.Tape s p live → (s.reg 24).val=live.length → p+3*live.length<2^b →
      ∃ t k, Exec patch s k t ∧ k ≤ 25*live.length+18 ∧
        Edit.Initial z t a f ∧ t.reg 226=word b z.q.top ∧ t.reg 141=s.reg 141 ∧
        t.reg 170=word b 0 ∧ t.reg 140=s.reg 140 ∧ t.reg 230=s.reg 230 ∧
        ∀ x : Word b, (x.val<a ∨ a+8*(u.q.labels.length+r) ≤ x.val) →
          (x.val<p+2*live.length ∨ p+3*live.length≤x.val) → t.mem x=s.mem x := by
  intro live tape len high
  obtain ⟨path,ds,read,chunks,nd,spec⟩ := h.changes hr cur
  let v := execute pointers s
  have inp := input tape high hw reg len
  obtain ⟨w,i,parse,paid,out,frame⟩ := Parser.execution inp (by rw [read];simp)
  rw [read] at out
  obtain ⟨flag,depth,room,stack⟩ := out
  have pins := Parser.preserved parse
  have kw : w.reg 230=word b a := (pins 230 (by decide)).trans key
  have lw : w.reg 140=word b u.q.labels.length := (pins 140 (by decide)).trans labels
  have pw : w.reg 163=word b (p+2*live.length) := (pins 163 (by decide)).trans inp.base
  have dw : w.reg 165=word b path.reverse.length := by rw [List.length_reverse,←depth,word_round]
  have data' : Edit.After u w a es f := by
    apply Emit.Old.keep data
    · rw [List.length_map,Physical.Book.Link.size];omega
    · intro x _ hx
      rw [List.length_map,Physical.Book.Link.size] at hx
      exact frame x (.inl (by omega))
  obtain ⟨o,k,go,cost,update,fr,ctrl⟩ := run chunks nd (tagBound align)
    (by omega) (by omega) (by rw [List.length_reverse];omega)
    kw lw pw dw stack.forward
  have new := new_keys h align data' update spec small fit top
  let t := execute finish o
  have clock : t.reg 226=word b z.q.top := by
    change Bin.eval .add (o.reg 226) (word b 1) = _
    have addr : w.reg 226=word b (u.q.top+es.length) := (pins 226 (by decide)).trans time
    rw [ctrl.2.2.1,addr,wAdd,(result h).2.1]
  have exec : Exec patch s (4+(i+(k+2))) t :=
    .seq (block_exec _ _) (.seq parse (.seq go (block_exec _ _)))
  refine ⟨t,_,exec,?_,?_,clock,ctrl.1.trans (pins 141 (by decide)),ctrl.2.1.trans flag,
    ctrl.2.2.2.2.trans (pins 140 (by decide)),ctrl.2.2.2.1.trans (pins 230 (by decide)),?_⟩
  · rw [List.length_reverse] at cost
    omega
  · exact fun j e he => new j e he
  · intro x outside free
    exact (fr x outside).trans (frame x (by omega))

end WMI.PivotCache.Promote
