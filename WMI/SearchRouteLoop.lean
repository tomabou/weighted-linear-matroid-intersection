import WMI.SearchRouteParent

/-! # Executing one merge over a child tape, with early exit -/
namespace WMI.Search.RouteRAM
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}


theorem Weave.marker_bound {ys' : List Packet} (h : Weave rows i xs ys zs) (eq : ys=marker j::ys') :
    j ≤ i+xs.length := by
  induction h with
  | halt => contradiction
  | endAt => cases eq;rfl
  | slot => cases eq;omega
  | add x _ _ ih => have := ih eq;rw [List.length_cons];omega
  | copy good => cases eq;exact False.elim good

theorem Ready.nonzero (h : Ready s p i q d c xs (y::ys)) : s.reg 3 ≠ word b 0 := by
  have := h.fit
  have bound := h.new
  rw [List.length_cons] at bound
  rw [h.count,List.length_cons];exact Emit.nz (by omega) (by omega)

theorem skip (h : Ready s p i q d c xs (marker i::ys)) (rows : Bool) :
    ∃ t, Exec (step rows) s 10 t ∧ Ports t (p+2) (i+1) (q+2) ys.length d c ∧ t.mem=s.mem := by
  obtain ⟨post,_,tag,_,test⟩ := h.probe
  have eq : (execute ask s).reg 10=word b 0 := by
    change (execute ask s).reg 10 = Bin.eval .lt (word b i) (word b i) at test
    rw [test,Bin.eval,ite_eq_right (by omega)]
  have := h.fit
  have le := h.new
  rw [List.length_cons] at le
  exact ⟨_,.seq (block_exec _ _) (.no tag (.no eq (.seq (block_exec _ _) (block_exec _ _)))),
    post.bump.consume (by omega),rfl⟩

theorem passthrough (h : Ready s p i q d c xs (y::ys)) (rows : Bool)
    (ordinary : plain y) (fit : d+2 < 2^b) :
    ∃ t, Exec (step rows) s 13 t ∧ Written s t d [y] ∧ Ready t p i (q+2) (d+2) (c+1) xs ys := by
  obtain ⟨post,mem,kind,arg,_⟩ := h.probe
  obtain ⟨done,after⟩ := post.push _ kind arg fit
  have nz : 0 < (request y).1 := by
    rcases y with (_|_|_|_|_|(_|_))|_|_ <;> first | contradiction | simp [request,Splice.tag,Parser.kind]
  have go : (execute ask s).reg 8 ≠ word b 0 := by
    rw [kind];exact Emit.nz nz ((Trim.decode y).1.trans_lt (by have := h.width;omega))
  have lo := h.old
  have hi := h.new
  rw [List.length_cons] at hi
  let t := execute nextChild (execute (put 8) (execute ask s))
  have w : Written s t d [y] := (done.before mem).after rfl
  refine ⟨t,.seq (block_exec _ _) (.yes go (.seq (block_exec _ _) (block_exec _ _))),w,
    ⟨after.consume (by omega),write_frame h.parents (by rw [words_length];omega) ?_,
      write_frame (s:=s) h.children.2.2 (by rw [words_length];omega) ?_,
      by omega,by omega,h.offsets,h.width,fit⟩⟩
  all_goals
    intro u _ hu
    rw [words_length] at hu
    exact w.2 u (.inl (by omega))

theorem advance (h : Ready s p i q d c (x::xs) (marker j::ys))
    (lt : i < j) (hi : j ≤ i+(x::xs).length) (rows : Bool)
    (fit : d+2*(passive rows x).length < 2^b) :
    let src := passive rows x
    ∃ t k, Exec (step rows) s k t ∧ k ≤ 37 ∧ Written s t d src ∧
      Ready t (p+2) (i+1) q (d+2*src.length) (c+src.length) xs (marker j::ys) := by
  obtain ⟨post,mem,tag,_,flag⟩ := h.probe
  have cap := h.offsets
  have nz : (execute ask s).reg 10 ≠ word b 0 := by
    change (execute ask s).reg 10=Bin.eval .lt (word b i) (word b j) at flag
    rw [flag,Bin.eval,word_exact (by omega),word_exact (by omega),ite_eq_left lt]
    exact Emit.nz (by decide) (by omega)
  obtain ⟨t,k,ex,price,out,next⟩ := parent post rows fit
  have w := out.before mem
  have a := h.old
  have b := h.new
  rw [List.length_cons] at a cap
  refine ⟨t,_,.seq (block_exec _ _) (.no tag (.yes nz ex)),?_,w,
    ⟨next,write_frame (s:=s) h.parents.2.2 (by rw [words_length];omega) ?_,
      write_frame h.children (by rw [words_length];omega) ?_,
      by omega,by omega,by omega,h.width,fit⟩⟩
  · change 4+(1+(1+k+1)) ≤ _
    omega
  all_goals
    intro u _ hu
    rw [words_length] at hu
    exact w.2 u (.inl (by omega))

theorem Weave.run (rel : Weave rows i xs ys zs)
    (h : Ready s p i q d c xs ys) (fit : d+2*zs.length < 2^b) :
    ∃ t k, Exec (loop rows) s k t ∧ k ≤ 39*xs.length+15*ys.length+1 ∧
      Written s t d zs ∧ t.reg 5=word b (c+zs.length) := by
  induction rel generalizing s p q d c with
  | halt => exact ⟨s,_,.stop h.count,by simp,⟨trivial,fun _ _ => rfl⟩,h.written⟩
  | endAt =>
    obtain ⟨t,ex,next,mem⟩ := skip h rows
    exact ⟨t,_,.more h.nonzero ex (.stop next.count),by simp,
      ⟨trivial,fun u _ => congrFun mem _⟩,next.written⟩
  | slot x _ ih =>
    obtain ⟨u,ex,next,mem⟩ := skip h rows
    have active := h.old
    have low := h.new
    have offsets := h.offsets
    rw [List.length_cons] at active low offsets
    have data := written_same mem h.parents.2.2
    obtain ⟨t,k,run,clock,out,cnt⟩ := ih
      ⟨next,data,written_same mem h.children.2.2,
        by omega,by omega,by omega,h.width,h.fit⟩ fit
    exact ⟨t,_,.more h.nonzero ex run,by rw [List.length_cons,List.length_cons];omega,
      out.before mem,cnt⟩
  | add x before next ih =>
    rw [List.length_append] at fit
    obtain ⟨u,j,ex,price,out,post⟩ := advance h before
      (by rw [List.length_cons];have := next.marker_bound rfl;omega) rows (by omega)
    obtain ⟨t,k,run,clock,more,cnt⟩ := ih post (by omega)
    refine ⟨t,_,.more h.nonzero ex run,by rw [List.length_cons];omega,
      out.seq more post.fit,?_⟩
    rw [List.length_append,cnt,Nat.add_assoc]
  | copy ordinary _ ih =>
    rw [List.length_cons] at fit
    obtain ⟨u,ex,out,post⟩ := passthrough h rows ordinary (by omega)
    obtain ⟨t,k,run,clock,more,cnt⟩ := ih post (by omega)
    refine ⟨t,_,.more h.nonzero ex run,by rw [List.length_cons];omega,
      out.seq more post.fit,?_⟩
    rw [List.length_cons,cnt]
    congr 1;omega


structure Args (s : State b) (p q d : ℕ) (xs : List Token) (ys : List Packet) : Prop where
  parent : s.reg 0=word b p
  child : s.reg 2=word b q
  remaining : s.reg 3=word b ys.length
  output : s.reg 4=word b d
  parents : Lanes.Written s p (words tag xs)
  children : Lanes.Written s q (words request ys)
  old : p+2*xs.length ≤ d
  new : q+2*ys.length ≤ d
  width : 30 < 2^b
  fit : d+2*(2*xs.length+ys.length) < 2^b

theorem exec (h : Args s p q d xs ys) (rel : Weave rows 0 xs ys zs) :
    ∃ t k, Exec (code rows) s k t ∧ k ≤ 39*xs.length+15*ys.length+5 ∧
      Written s t d zs ∧ (t.reg 5).val=zs.length := by
  let u := execute init s
  have fit := h.fit
  have sz := rel.size
  have ready : Ready u p 0 q d 0 xs ys :=
    ⟨⟨h.parent,rfl,h.child,h.remaining,h.output,rfl,rfl,rfl⟩,
      written_same (s:=s) rfl h.parents,written_same (s:=s) rfl h.children,h.old,h.new,
      by omega,h.width,by omega⟩
  obtain ⟨t,k,ex,price,out,cnt⟩ := rel.run ready (by omega)
  refine ⟨t,_,.seq (block_exec _ _) ex,?_,out.before (s:=s) rfl,?_⟩
  · change 4+k ≤ _
    omega
  · rw [cnt,Nat.zero_add,word_exact (by omega)]

theorem preserve (run : Exec (code rows) s k t) (j : Reg) (lo : 14 ≤ j.val) :
    t.reg j=s.reg j := by
  have ne (i : Reg) (h : i.val<14) : j ≠ i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [code,init,loop,step,ask,choose,copyOne,inheritOne,put,nextChild,loadParent,
    nextParent,skipOne,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.RouteRAM
