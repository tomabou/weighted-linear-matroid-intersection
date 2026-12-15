import WMI.SearchDualLook

/-! # Exact chronological two-channel assembler, no mixed rectangle -/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

variable {a' p' q' d' z w m : ℕ} {B : Nested.Dispatch.Panel b}

variable {c' n' : ℕ} {tokens : List Token}

theorem reply (h : Input f prior s q d c j k (.row v::ys))
    (fit : d+2*(fresh f prior v).length < 2^b) :
    let ts := fresh f prior v
    ∃ t cpu j' k', Exec step s cpu t ∧ cpu+j'+k' ≤ 22+j+k ∧ Done s t d ts ∧
      Input f (v::prior) t (q+2) (d+2*ts.length) (c+ts.length) j' k' ys := by
  intro ts
  obtain ⟨nz,flag⟩ := side_bit h
  let u := execute probe (execute Splice.ahead s)
  have ports : Ports u (q+2) ys.length d c := by
    have P := (peek h).1
    exact ⟨P.read,P.left,P.dest,P.one,P.count⟩
  have hold (r : Reg) (low : r.val < 72) : u.reg r=s.reg r := by
    have ne (j : Reg) (hi : 72 ≤ j.val) : r ≠ j := by rintro rfl;omega
    exact PivotCache.Move.Preserves.value (Exec.seq (block_exec Splice.ahead s)
      (block_exec probe (execute Splice.ahead s)))
      (by simp only [Splice.ahead,probe,block,PivotCache.Move.Preserves]
          repeat' first | constructor | exact ne _ (by decide))
  have move (i : Bool) (fee : ℕ) (r : Bank f i prior (.row v::ys) s d fee) :
      Bank f i prior (.row v::ys) u d fee :=
    r.frame le_rfl h.fit (fun _ _ => rfl) (fun r hr _ => hold r hr)
  have left := move false _ h.left
  have right := move true _ h.right
  cases hv : side v with
  | false =>
    rw [hv] at flag
    obtain ⟨t,cpu,j',run,le,w,post,main,m⟩ := serve_one left hv ports fit
    have other := Bank.jump (i:=false) right hv (Nat.le_add_right _ _) fit
      (fun z hz => w.2 z (.inl hz)) m
    have done := done_pre (s:=s) (t:=u) rfl w
    refine ⟨t,_,j',k,.seq (block_exec _ _) (.yes nz
       (.seq (block_exec _ _) (.no flag run))),?_,done,h.tail post main other done fit⟩
    change 7+(1+(3+(1+cpu))+1)+j'+k ≤ _
    omega
  | true =>
    rw [hv] at flag
    have pos : u.reg 81 ≠ word b 0 := by
      unfold u;rw [flag]
      exact Emit.nz (by decide) (by change 1<2^b;have := h.width;omega)
    obtain ⟨t,cpu,k',run,le,w,post,main,m⟩ := serve_one right hv ports fit
    have other := Bank.jump (i:=true) left hv (Nat.le_add_right _ _) fit
      (fun z hz => w.2 z (.inl hz)) m
    have done := done_pre (s:=s) (t:=u) rfl w
    refine ⟨t,_,j,k',.seq (block_exec _ _) (.yes nz
       (.seq (block_exec _ _) (.yes pos run))),?_,done,h.tail post other main done fit⟩
    change 7+(1+(3+(1+cpu+1))+1)+j+k' ≤ _
    omega

theorem walk (h : Input f prior s q d c j k ys)
    (fit : d+2*(firstRows f.dag.columns f.dag.support prior ys).length < 2^b) :
    let ts := firstRows f.dag.columns f.dag.support prior ys
    ∃ t cpu, Exec loop s cpu t ∧ cpu ≤ 24*ys.length+j+k+1 ∧ Done s t d ts ∧
      t.reg 80=word b (c+ts.length) := by
  induction ys generalizing s q d c j k prior with
  | nil => exact ⟨s,1,.stop h.ports.left,by omega,⟨trivial,fun _ _ => rfl⟩,h.ports.count⟩
  | cons x xs ih =>
    have left : s.reg 73 ≠ word b 0 := by
      have room := h.room
      have width := h.fit
      rw [List.length_cons] at room
      rw [h.ports.left,List.length_cons]
      exact Emit.nz (by omega) (by omega)
    cases x with
    | frame e =>
      rw [firstRows,List.length_cons] at fit
      obtain ⟨t,go,w,post⟩ := inert h (tok:=.keep e) rfl rfl (fun _ => rfl) (by omega)
      obtain ⟨u,r,ex,le,done,ct⟩ := ih post (by omega)
      dsimp only [firstRows]
      rw [List.length_cons]
      refine ⟨u,_,.more left go ex,by omega,w.join done post.fit,?_⟩
      rw [ct,List.length_cons];congr 1;omega
    | seed e =>
      rw [firstRows,List.length_cons] at fit
      obtain ⟨t,go,w,post⟩ := inert h (tok:=.plain e) rfl rfl (fun _ => rfl) (by omega)
      obtain ⟨u,r,ex,le,done,ct⟩ := ih post (by omega)
      dsimp only [firstRows]
      rw [List.length_cons]
      refine ⟨u,_,.more left go ex,by omega,w.join done post.fit,?_⟩
      rw [ct,List.length_cons];congr 1;omega
    | row v =>
      let mid := fresh f prior v
      let rest := firstRows f.dag.columns f.dag.support (v::prior) xs
      change d+2*(mid++rest).length < 2^b at fit
      rw [List.length_append] at fit
      obtain ⟨t,cpu,j',k',go,price,w,post⟩ := reply h (by change d+2*mid.length < _;omega)
      obtain ⟨u,r,ex,le,done,ct⟩ := ih post (by change d+2*mid.length+2*rest.length < _;omega)
      dsimp only [firstRows]
      rw [List.length_cons]
      refine ⟨u,_,.more left go ex,by omega,w.join done post.fit,?_⟩
      rw [List.length_append,ct,Nat.add_assoc];rfl


theorem responses_size (h : Ready f i C prior (.row v::ys) rs) (hit : side v=i) :
    (fresh f prior v).length + bits (rs.drop C.k) = bits rs := by
  have eq := (picked h hit).2.2.1
  rw [←eq,cross_length,←bits_append,List.take_append_drop]

theorem length_limit {A D : Slots b} {us vs : Parts}
    (left : Ready f false A prior ys us) (right : Ready f true D prior ys vs) :
    (firstRows f.dag.columns f.dag.support prior ys).length ≤ ys.length+bits us+bits vs := by
  induction ys generalizing us vs prior with
  | nil => simp [firstRows]
  | cons x xs ih =>
    cases x with
    | frame | seed =>
      have limit := ih left right
      rw [firstRows,List.length_cons,List.length_cons];omega
    | row v =>
      change (fresh f prior v ++ firstRows f.dag.columns f.dag.support (v::prior) xs).length ≤ _
      rw [List.length_append,List.length_cons]
      cases e : side v with
      | false =>
        have eq := responses_size left e
        have limit := ih (picked left e).2.2.2 (passed right (by simp [e]))
        omega
      | true =>
        have eq := responses_size right e
        have limit := ih (passed left (by simp [e])) (picked right e).2.2.2
        omega

structure Args (f : Frozen) (s : State b) (q d j k : ℕ) (ys : List Packet) : Prop where
  read : s.reg 72=word b q
  count : s.reg 73=word b ys.length
  dest : s.reg 74=word b d
  width : 30 < 2^b
  order : Paired ys
  left : Bank f false [] ys s d j
  right : Bank f true [] ys s d k
  tape : Lanes.Written s q (words request ys)
  room : q+2*ys.length ≤ d
  fit : d+2*(firstRows f.dag.columns f.dag.support [] ys).length < 2^b

theorem exec (h : Args f s q d j k ys) :
    let ts := firstRows f.dag.columns f.dag.support [] ys
    ∃ t cpu, Exec code s cpu t ∧ cpu ≤ 24*ys.length+j+k+3 ∧ Done s t d ts ∧
      (t.reg 80).val=ts.length := by
  let u := execute init s
  have fit := h.fit
  have pre : Input f [] u q d 0 j k ys := by
    have next {i : Bool} {j : ℕ} (ready : Bank f i [] ys s d j) : Bank f i [] ys u d j := by
      refine ready.frame le_rfl (by omega) (fun _ _ => rfl) ?_
      intro r hr _
      apply PivotCache.Move.Preserves.value (block_exec init s)
      have ne (i : Reg) (h : 72 ≤ i.val) : r ≠ i := by rintro rfl;omega
      simp only [init,block,PivotCache.Move.Preserves]
      repeat' first | constructor | exact ne _ (by decide)
    exact ⟨⟨h.read,h.count,h.dest,rfl,rfl⟩,h.width,h.order,next h.left,next h.right,
      written_same (s:=s) rfl h.tape,h.room,by omega⟩
  obtain ⟨t,n,go,le,done,ct⟩ := walk pre fit
  refine ⟨t,_,.seq (block_exec _ _) go,?_,done_pre (t:=u) rfl done,?_⟩
  · change 2+n ≤ _;omega
  · rw [ct,Nat.zero_add,word_exact (by omega)]

theorem preserve (run : Exec code s n t) (j : Reg) (hi : 87 ≤ j.val) : t.reg j=s.reg j := by
  have ne (r : Reg) (h : r.val<87) : j ≠ r := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [code,loop,step,action,Splice.ahead,Splice.push,init,respond,probe,serve,recall,
    Splice.expand,Splice.setup,Splice.stripes,stripe,header,lanes,emit,loadLane,push,bump,
    block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Dual
