import WMI.SearchNestedZone

/-! # Physical cap, projection and reverse weave instructions -/
namespace WMI.Search.Nested.Dispatch
open WMI.RAM WMI.Search.Cut WMI.Search.Splice WMI.Search.Cross WMI.Search.RouteRAM
variable {f : Frozen} {top : ℕ} {xs : List Token} {ys zs : List Packet} {caps : Budget}
variable {b i j k l p q d a e c h n m pc : ℕ} {s t u : State b} {load : Cmd}

variable {shield : Reg → Prop} {x : Line} {ls rs : List Line} {P Q : State b → Prop}

def Tokens (p : ℕ) (xs : List Token) (t : State b) :=
  Lanes.Written t p (words tag xs) ∧ (t.reg 24).val=xs.length

def Packets (d : ℕ) (caps : Budget) (ys : List Packet) (t : State b) :=
  Atom.Prepared t d ys ∧ (t.reg 27).val=(Trim.accepted caps ys).toNat

theorem cap_run {r : Reg} (h : Control s pc n caps)
    (ptr : s.reg 20=word b d) (len : (s.reg r).val=ys.length)
    (data : Lanes.Written s d (words request ys)) (fit : d+2*ys.length<2^b) :
    ∃ t j, Exec (cap r) s j t ∧ j ≤ 21*ys.length+9 ∧
      Packets d caps (clip Packet.cost caps ys) t ∧
      t.mem=s.mem ∧ (∀ i : Reg, 87 ≤ i.val → t.reg i=s.reg i) := by
  let u := execute [.mov 21 r,.mov 22 90,.mov 23 91] s
  have ready : Trim.Args u d caps ys := by
    refine ⟨ptr,?_,h.left,h.right,by have := h.width;omega,h.limits,
      written_same (s:=s) rfl data,fit⟩
    change s.reg r=_
    rw [←len,word_round]
  obtain ⟨t,j,go,le,done⟩ := Trim.exec ready
  have size := (Recursive.clip_sublist Packet.cost caps ys).length_le
  refine ⟨t,_,.seq (block_exec _ _) go,?_,⟨⟨done.tape,done.count,done.callers⟩,?_⟩,done.mem,?_⟩
  · change 3+j ≤ _;omega
  · rw [accepts];exact done.accept
  · intro i hi
    refine (trim_keep go i (.inr (by omega))).trans ?_
    have ne (j : Reg) (h : j.val < 87) : i ≠ j := by rintro rfl;omega
    exact PivotCache.Move.Preserves.value (block_exec _ _)
      (by simp only [block,PivotCache.Move.Preserves]
          repeat' first | constructor | exact ne _ (by decide))

def projectLine (p a k d : ℕ) : Line := ⟨.pull,p,a,k,d⟩

theorem project (input : Tokens p xs s)
    (rank : ∀ x ∈ xs, Pull.Item s a d f.rank x)
    (small : f.cut < 2^b) (sep : p+2*xs.length ≤ d)
    (space : d+2*(2*xs.length+1) ≤ e) (fit : e < 2^b) :
    Proc load shield caps d e [projectLine p a f.cut d] (29*xs.length+36) s
      (Tokens d (calls f xs)) := by
  apply singleton
  intro pc n h dec
  let u := execute fetch s
  have data : Pull.Args u p a f.cut d f.rank xs := by
    refine ⟨dec.input,?_,dec.arg,dec.parm,dec.dest,fun x hx =>
      (rank _ hx).frame (by omega) le_rfl (fun _ _ => rfl),small,h.width,sep,
      by omega,written_same (s:=s) rfl input.1⟩
    rw [show u.reg 1=s.reg 24 from rfl,←input.2,word_round]
  obtain ⟨v,k,go,le,w,_,ct⟩ := Pull.exec data
  let t := (Op.mov 24 5).exec v
  have regs (i : Reg) (hi : 87 ≤ i.val) : t.reg i=u.reg i := by
    have ne : i ≠ 24 := by rintro rfl;revert hi;decide
    rw [show t.reg i=v.reg i from State.put_ne _ _ ne,Pull.preserve go _ (by omega)]
  have size : (calls f xs).length ≤ 2*xs.length+1 := by
    rw [calls,pull_len]
    have := List.countP_le_length (p:=active f.rank f.cut) (l:=xs)
    omega
  refine ⟨t,_,.seq go .op,by omega,fun i hi _ => regs i hi,⟨?_,?_⟩,
    written_same (s:=v) rfl w.1,ct⟩
  · intro z hz
    exact w.2 z (by change _ ∨ d+2*(calls f xs).length ≤ _;omega)
  · intro i hi _
    refine (regs i (by omega)).trans ?_
    have ne (j : Reg) (h : j.val < 87 ∨ j.val ≤ 91) : i ≠ j := by rintro rfl;omega
    exact PivotCache.Move.Preserves.value (block_exec fetch s)
      (by simp only [fetch,block,PivotCache.Move.Preserves]
          repeat' first | constructor | exact ne _ (by decide))

def joinLine (rows : Bool) (p q d : ℕ) : Line := ⟨.join rows,p,q,0,d⟩

theorem meld {rows : Bool} {out : List Packet} (parent : Lanes.Written s p (words tag xs))
    (input : Atom.Prepared s q ys) (old : p+2*xs.length ≤ d) (new : q+2*ys.length ≤ d)
    (space : d+2*(2*xs.length+ys.length) ≤ e) (fit : e < 2^b)
    (rel : Weave rows 0 xs ys out) (eq : clip Packet.cost caps out=zs) :
    Proc load shield caps d e [joinLine rows p q d] (81*xs.length+36*ys.length+41) s
      (Packets d caps zs) := by
  apply singleton
  intro pc n h dec
  let u := execute [.mov 20 4,.mov 3 24] (execute fetch s)
  have data : RouteRAM.Args u p q d xs ys := by
    refine ⟨dec.input,dec.arg,?_,dec.dest,written_same (s:=s) rfl parent,
      written_same (s:=s) rfl input.1,old,new,h.width,by omega⟩
    change s.reg 24=_
    rw [←input.2.1,word_round]
  obtain ⟨v,k,go,le,w,ct⟩ := RouteRAM.exec data rel
  have keep (i : Reg) (hi : 87 ≤ i.val) : v.reg i=(execute fetch s).reg i := by
    rw [RouteRAM.preserve go _ (by omega)]
    have ne (j : Reg) (h : j.val<87) : i ≠ j := by rintro rfl;omega
    exact PivotCache.Move.Preserves.value (block_exec _ _)
      (by simp only [block,PivotCache.Move.Preserves]
          repeat' first | constructor | exact ne _ (by decide))
  have size := rel.size
  obtain ⟨t,j,ex,fee,done,mem,fr⟩ :=
    cap_run (d:=d) (h.keep (fun i hi _ => keep i hi)) ((RouteRAM.preserve go 20 (by decide)).trans dec.dest)
      ct w.1 (by omega)
  rw [eq] at done
  refine ⟨t,_,.seq (block_exec _ _) (.seq go ex),?_,
    fun i hi _ => (fr i hi).trans (keep i hi),⟨?_,?_⟩,done⟩
  · change 2+(k+j)+25 ≤ _;omega
  · exact fun z hz => (congrFun mem _).trans (w.2 z (by omega))
  · intro i hi _
    refine ((fr i (by omega)).trans (keep i (by omega))).trans ?_
    have ne (j : Reg) (h : j.val ≤ 91) : i ≠ j := by rintro rfl;omega
    exact PivotCache.Move.Preserves.value (block_exec fetch s)
      (by simp only [fetch,block,PivotCache.Move.Preserves]
          repeat' first | constructor | exact ne _ (by decide))


theorem fetch_kept (s : State b) (i : Reg) (hi : 92 ≤ i.val) :
    (execute fetch s).reg i=s.reg i := by
  have ne (j : Reg) (h : j.val ≤ 91) : i ≠ j := by rintro rfl;omega
  exact PivotCache.Move.Preserves.value (block_exec fetch s)
    (by simp only [fetch,block,PivotCache.Move.Preserves]
        repeat' first | constructor | exact ne _ (by decide))

def leafLine (p d : ℕ) (J : Atom.Job) : Line := ⟨.leaf,p,d,J.a,J.z⟩

theorem leaf {J : Atom.Job} (input : Tokens p xs s) (ok : Atom.Silent f top)
    (ranges : ∀ x ∈ xs, Atom.Limited f top x)
    (headers : ∀ x ∈ xs, Atom.Entry J s (Atom.highMode f) x)
    (labels : J.a+32*J.n ≤ J.z)
    (old : p+2*xs.length ≤ J.z) (gap : J.z+8*J.n ≤ d)
    (space : d+10*xs.length ≤ e) (fit : e < 2^b) :
    Proc load shield caps J.z e [leafLine p d J] (234*xs.length+47) s
      (Packets d caps (result f xs caps)) := by
  apply singleton
  intro pc n h dec
  let u := execute [.mov 20 2,.mov 5 4,.mov 4 3] (execute fetch s)
  have args : Atom.Reuse.Args J u p d (Atom.highMode f) xs := by
    refine ⟨⟨written_same (s:=s) rfl input.1,
      fun x hx => (headers _ hx).frame labels (by omega) (fun _ _ => rfl),
      labels,old,gap,by omega⟩,dec.input,?_,dec.arg,dec.parm,dec.dest,h.width,by omega⟩
    change s.reg 24=_
    rw [←input.2,word_round]
  obtain ⟨v,k,go,le,w,ct⟩ := Atom.Reuse.exec args true
  have keep (i : Reg) (hi : 87 ≤ i.val) : v.reg i=(execute fetch s).reg i := by
    rw [Atom.Reuse.preserves go _ (by omega)]
    have ne (j : Reg) (h : j.val<87) : i ≠ j := by rintro rfl;omega
    exact PivotCache.Move.Preserves.value (block_exec _ _)
      (by simp only [block,PivotCache.Move.Preserves]
          repeat' first | constructor | exact ne _ (by decide))
  have size := Atom.bound true (Atom.highMode f) xs []
  obtain ⟨t,j,ex,fee,done,mem,fr⟩ := cap_run (d:=d) (h.keep (fun i hi _ => keep i hi))
    ((Atom.Reuse.preserves go 20 (by decide)).trans dec.arg) ct w.1 (by omega)
  rw [Atom.high_forest ok ranges] at done
  refine ⟨t,_,.seq (block_exec _ _) (.seq go ex),?_,
    fun i hi _ => (fr i hi).trans (keep i hi),⟨?_,?_⟩,done⟩
  · change 3+(k+j)+25 ≤ _;omega
  · exact fun z hz => (congrFun mem _).trans (w.2 z (by omega) (by omega))
  · intro i hi _
    exact ((fr i (by omega)).trans (keep i (by omega))).trans (fetch_kept s i hi)

end WMI.Search.Nested.Dispatch

