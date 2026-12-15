import WMI.SearchRouteSelect

/-! # Child clip, stable inverse projection, then parent clip on the same RAM -/
namespace WMI.Search.RouteRAM
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}


theorem trim_keep (run : Exec Trim.code s k t) (j : Reg) (lo : j.val < 20 ∨ 34 ≤ j.val) :
    t.reg j=s.reg j := by
  have ne (i : Reg) (ok : 20 ≤ i.val ∧ i.val < 34) : j ≠ i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [Trim.code,Trim.init,Trim.loop,Trim.step,Trim.read,Trim.pass,
    Trim.take,Trim.reject,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

theorem accepts (caps : Budget) (ys : List Packet) :
    Trim.accepted caps (clip Packet.cost caps ys) = Trim.accepted caps ys := by
  induction ys generalizing caps with
  | nil => rfl
  | cons y ys ih =>
    rw [clip_cons,Trim.accepted,Trim.accepted]
    by_cases stop' : stop caps y.cost=true
    · rw [ite_eq_left stop',ite_eq_left stop']
    · rw [ite_eq_right stop',ite_eq_right stop',ite_eq_right stop',ih]

def save : List Op := [.mov 18 22,.mov 19 23,.mov 20 16,.mov 21 3]
def weave : List Op := [.mov 0 14,.mov 2 16,.mov 3 24,.mov 4 17]
def finish : List Op := [.mov 20 17,.mov 21 5,.mov 22 18,.mov 23 19]
def close (rows : Bool) := Cmd.seq (block save) <|
  .seq Trim.code (.seq (block weave) (.seq (code rows) (.seq (block finish) Trim.code)))

structure Return (s : State b) (p q d : ℕ) (caps : Budget)
    (xs : List Token) (ys : List Packet) : Prop where
  parent : s.reg 14=word b p
  source : s.reg 16=word b q
  dest : s.reg 17=word b d
  count : s.reg 3=word b ys.length
  limit : Atom.BudgetInput s caps
  parents : Lanes.Written s p (words tag xs)
  children : Lanes.Written s q (words request ys)
  old : p+2*xs.length ≤ d
  new : q+2*ys.length ≤ d
  width : 30 < 2^b
  fit : d+2*(2*xs.length+ys.length) < 2^b

def closeCost (m n : ℕ) := 81*m+57*n+29

def Capped (s t : State b) (d count : ℕ) (caps : Budget) (zs : List Packet) :=
  Atom.Prepared t d (clip Packet.cost caps zs) ∧
    (t.reg 27).val=(Trim.accepted caps zs).toNat ∧
    Parser.Frame s t d (2*count)

theorem closed {want : Token → Bool} {body : Token → Skeleton} {m : Seen}
    (ok : Family want body)
    (h : Return s p q d caps xs (scan (forest body (pull want 0 xs)) m).1) (rows : Bool) :
    let ys := (scan (forest body (pull want 0 xs)) m).1
    let zs := (scan (forest (mixed rows want body) xs) m).1
    ∃ t k, Exec (close rows) s k t ∧ k ≤ closeCost xs.length ys.length ∧
      Capped s t d (2*xs.length+ys.length) caps zs ∧
      (clip Packet.cost caps zs).length ≤ 2*xs.length+ys.length := by
  intro ys zs
  let u := execute save s
  have fit : d+2*(2*xs.length+ys.length) < 2^b := h.fit
  have old := h.old
  have new : q+2*ys.length ≤ d := h.new
  have width := h.width
  have child : Trim.Args u q caps ys :=
    ⟨h.source,h.count,h.limit.left,h.limit.right,by omega,h.limit.width,
      written_same (s:=s) rfl h.children,by omega⟩
  obtain ⟨v,low,go,price,written⟩ := Trim.exec child
  have raw := (Recursive.clip_sublist Packet.cost caps ys).length_le
  let a := execute weave v
  have merge : Args a p q d xs (clip Packet.cost caps ys) := by
    refine ⟨(trim_keep go 14 (by decide)).trans h.parent,
      (trim_keep go 16 (by decide)).trans h.source,?_,
      (trim_keep go 17 (by decide)).trans h.dest,
      written_same (s:=s) written.mem h.parents,
      written_same (s:=v) rfl written.tape,old,by omega,width,by omega⟩
    change v.reg 24=_
    rw [←written.count,word_round]
  obtain ⟨out,rel,eq⟩ := restore (rows:=rows) (i:=0) (xs:=xs) ok m caps
  change Weave rows 0 xs (clip Packet.cost caps ys) out at rel
  change clip Packet.cost caps out=clip Packet.cost caps zs at eq
  obtain ⟨w,mid,ex,time,records,ct⟩ := exec merge rel
  let e := execute finish w
  have size := rel.size
  have recheck : Trim.Args e d caps out := by
    refine ⟨(preserve ex 17 (by decide)).trans ((trim_keep go 17 (by decide)).trans h.dest),?_,
      (preserve ex 18 (by decide)).trans ((trim_keep go 18 (by decide)).trans h.limit.left),
      (preserve ex 19 (by decide)).trans ((trim_keep go 19 (by decide)).trans h.limit.right),
      by omega,h.limit.width,written_same (s:=w) rfl records.1,by omega⟩
    change w.reg 5=_
    rw [←ct,word_round]
  obtain ⟨t,high,yes,le,result⟩ := Trim.exec recheck
  have final := (Recursive.clip_sublist Packet.cost caps out).length_le
  have ok' : Trim.accepted caps out = Trim.accepted caps zs := by
    rw [←accepts caps out,eq,accepts]
  rw [eq,ok'] at result
  refine ⟨t,_,.seq (block_exec _ _) (.seq go (.seq (block_exec _ _)
    (.seq ex (.seq (block_exec _ _) yes)))),?_,
    ⟨⟨result.tape,result.count,result.callers⟩,result.accept,?_⟩,?_⟩
  · change 4+(low+(4+(mid+(4+high)))) ≤ _
    unfold closeCost
    omega
  · intro z hz
    exact (congrFun result.mem z).trans ((records.2 _ (by omega)).trans
      (congrFun written.mem _))
  · rw [←eq];omega

end WMI.Search.RouteRAM
