import WMI.SearchAtomABI

/-! # Correctness of the mark-and-expand code generator -/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}


theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.mul_mod]

theorem Live.unchanged (h : Live J s p r d c g m) (mem : t.mem = s.mem)
    (reg : ∀ i : Reg, i.val < 8 → t.reg i=s.reg i) : Live J t p r d c g m := by
  have data : Marks J t m := by intro w hw;rw [mem];exact h.data w hw
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,data,h.widthOK,h.gap,h.fit⟩,?_⟩
  all_goals rw [reg _ (by decide)]
  · exact h.read
  · exact h.left
  · exact h.dest
  · exact h.count
  · exact h.base
  · exact h.marks
  · exact h.one
  · exact h.key

theorem Live.locate (h : Live J s p r d c g m) (key : Parser.label v = g) :
    let t := execute (test (Emit.knd v)) s
    Live J t p r d c g m ∧ t.mem=s.mem ∧
      t.reg 9=word b (index J v) ∧ t.reg 10=s.mem (word b (index J v)) := by
  intro t
  have ptr : t.reg 9=word b (index J v) := by
    change Bin.eval .add (Bin.eval .add (s.reg 5)
      (Bin.eval .mul (word b 8) (s.reg 7))) (word b (Emit.knd v)) = _
    rw [h.marks,h.key,mul,Parser.add,Parser.add,index,key]
  refine ⟨⟨⟨⟨h.read,h.left,h.dest,h.count,h.base,h.marks,h.one⟩,h.data,h.widthOK,
    h.gap,h.fit⟩,h.key⟩,rfl,ptr,?_⟩
  rw [←ptr];rfl

theorem Live.set (h : Live J s p r d c g m) (hv : Parser.label v < J.n)
    (ptr : s.reg 9=word b (index J v)) :
    let t := (Op.store 9 6).exec s
    Live J t p r d c g (v::m) ∧
      ∀ u : Word b, (u.val < J.z ∨ J.z+8*J.n ≤ u.val) → t.mem u=s.mem u := by
  intro t
  have lo := h.gap
  have hi := h.fit
  have iv := inside hv
  have mem : t.mem=(s.write (word b (index J v)) (word b 1)).mem := by
    change (s.write (s.reg 9) (s.reg 6)).mem = _
    rw [ptr,h.one]
  refine ⟨⟨⟨⟨h.read,h.left,h.dest,h.count,h.base,h.marks,h.one⟩,?_,h.widthOK,
    h.gap,h.fit⟩,h.key⟩,?_⟩
  · intro w hw
    rw [mem]
    by_cases he : w=v
    · subst w
      have nz := Emit.nz (b:=b) (i:=1) (by decide) (by have := h.widthOK;omega)
      simp [nz]
    have iw := inside hw
    have ne : word b (index J w) ≠ word b (index J v) := by
      intro eq
      have val := congrArg Fin.val eq
      rw [word_exact (by omega),word_exact (by omega)] at val
      exact he (inj val)
    rw [State.write_ne _ _ ne,h.data _ hw]
    simp [he]
  · intro u hu
    rw [mem,State.write_ne]
    intro eq
    rw [eq,word_exact (by omega)] at hu
    omega

theorem compile_tree (x : Skeleton) (h : Live J s p r d c g m) (sm : g < J.n)
    (loc : Local g x) (fit : d+2*(scan x m).1.length < 2^b) :
    let z := scan x m
    ∃ t k, Exec (compileTree x) s k t ∧ k ≤ amount x ∧ Out J s t d z.1 ∧
      Live J t p r (d+2*z.1.length) (c+z.1.length) g z.2 := by
  induction x generalizing s d c m with
  | nil =>
    exact ⟨s,0,.skip,le_rfl,⟨trivial,fun _ _ _ => rfl⟩,h⟩
  | emit x =>
    let u := (Op.lit 8 (request x).1).exec s
    have y : Live J u p r d c g m :=
      ⟨⟨⟨h.read,h.left,h.dest,h.count,h.base,h.marks,h.one⟩,h.data,h.widthOK,
      h.gap,h.fit⟩,h.key⟩
    obtain ⟨out,post⟩ := y.out (x:=x) fit rfl loc
    exact ⟨_,_,block_exec _ _,le_rfl,out.before (s:=s) (fun _ _ => rfl),post⟩
  | guard v x ih =>
    obtain ⟨same,body⟩ := loc
    have hv := same.trans_lt sm
    obtain ⟨ready,unchanged,ptr,mark⟩ := h.locate same
    simp only [scan,compileTree,amount] at fit ⊢
    have flag := h.data v hv
    by_cases old : v ∈ m
    · rw [ite_eq_left old]
      exact ⟨_,_,.seq (block_exec _ _) (.yes (by rw [mark];exact fun x => flag.mp x old)
        .skip),by change 8 ≤ 8+amount x;omega,⟨trivial,fun _ _ _ => rfl⟩,ready⟩
    · rw [ite_eq_right old] at fit ⊢
      obtain ⟨start,fr⟩ := ready.set hv ptr
      obtain ⟨y,cpu,run,le,out,post⟩ := ih start body fit
      refine ⟨y,_,.seq (block_exec _ _) (.no (by rw [mark];exact flag.mpr old)
        (.seq .op run)),?_,out.before (fun u hu => (fr u hu).trans
          (congrFun unchanged _)),post⟩
      change 6+(1+(1+cpu)) ≤ _
      omega
  | seq x y ix iy =>
    simp only [scan,compileTree,amount,List.length_append] at fit ⊢
    obtain ⟨z,hx,rx,tx,ox,post⟩ := ix h loc.1 (by omega)
    obtain ⟨t,hy,ry,ty,oy,post'⟩ := iy post loc.2 (by omega)
    refine ⟨t,_,.seq rx ry,by omega,ox.seq oy h.gap post.fit,?_⟩
    rwa [Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc c]

end WMI.Search.Atom
