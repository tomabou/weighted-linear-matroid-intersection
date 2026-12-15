import WMI.SearchEmitPorts

/-! # Leaf classification and the explicit stop latch -/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM
variable {b p z d k room : ℕ} {f : Frozen} {v : Node} {m : Marks} {s t : State b}
variable {ss : List Seed} {vs : Seen} {es : List Event} {E : Engine b f}

theorem roleBound (v : Node) : 0 < knd v ∧ knd v ≤ 6 := by
  rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;> simp [knd]

theorem Ready.leafCase (h : Ready E s p z d ss vs es m k)
    (hw : 11 < 2^b) (high : d+2*(es.length+1) < 2^b)
    (op : s.reg 27 = word b (knd v)) (val : s.reg 24 = word b (Parser.label v))
    (live : s.reg 18 = word b 1) (hf : leaf f v = true) :
    ∃ t clocks, Exec closing s clocks t ∧ clocks ≤ 11 ∧
      Ready E t p z d ss vs (es++[leafEvt v]) m k ∧
      Keep E s t ∧ t.reg 18 = word b (if halt f v then 0 else 1) := by
  have r := h.reg
  have checkVal : (execute check s).reg 25 = word b (if knd v = 6 then 1 else 0) := by
    change Bin.eval .eq (s.reg 27) (word b 6) = _
    rw [op,Bin.eval,word_exact ((roleBound v).2.trans_lt (by omega)),word_exact (by omega)]
  cases v with
  | source => contradiction
  | target i g =>
    cases i
    · let t := execute reject (execute check s)
      have keep : Keep E s t := by
        refine ⟨?_,fun _ _ => rfl⟩
        intro j hj
        apply PivotCache.Move.Preserves.value
          (Exec.seq (block_exec check s) (block_exec reject _))
        simp only [reject,check,block,PivotCache.Move.Preserves]
        repeat' first | constructor | exact later j hj _ (by decide)
      have main : Ready E t p z d ss vs es m k :=
        ⟨h.data.upper (fun _ _ => rfl),⟨r.ptr,r.roots,r.cursor,r.depth,r.dst,r.count,r.one,r.two⟩,
          h.hold⟩
      obtain ⟨done,key⟩ := main.saveEvent (e:=.reject false g) high rfl val
      have no : (execute check s).reg 25 = word b 0 := checkVal
      exact ⟨_,9,.seq (block_exec _ _) (.seq (.no no (block_exec _ _)) (block_exec _ _)),
        by decide,done,keep.join key,live⟩
    · let t := execute win (execute check s)
      have keep : Keep E s t := by
        refine ⟨?_,fun _ _ => rfl⟩
        intro j hj
        apply PivotCache.Move.Preserves.value
          (Exec.seq (block_exec check s) (block_exec win _))
        simp only [win,check,block,PivotCache.Move.Preserves]
        repeat' first | constructor | exact later j hj _ (by decide)
      have main : Ready E t p z d ss vs es m k :=
        ⟨h.data.upper (fun _ _ => rfl),⟨r.ptr,r.roots,r.cursor,r.depth,r.dst,r.count,r.one,r.two⟩,
          h.hold⟩
      obtain ⟨done,key⟩ := main.saveEvent (e:=.success g) high rfl val
      have yes : (execute check s).reg 25 ≠ word b 0 := by rw [checkVal]; exact nz (by change 0 < 1;decide) (by change 1 < 2^b;omega)
      refine ⟨_,11,.seq (block_exec _ _) (.seq (.yes yes (block_exec _ _)) (block_exec _ _)),
        by decide,done,keep.join key,?_⟩
      rw [ite_eq_left (show halt f (.target true g) = true from hf)]
      rfl

theorem open_pos (f : Frozen) (v : Node) : 1 ≤ (opening f.mate v).length := by
  rw [opens,List.length_cons]
  omega

theorem Ready.hit (h : Ready E s p z d ss vs es m k) (rep : Reply f s (some v))
    (live : s.reg 18 = word b 1) (hw : 11 < 2^b)
    (high : d+2*(es.length+(opening f.mate v).length)<2^b)
    (space : z+2*(vs.length+1) ≤ d) :
    ∃ t clocks, Exec reply s clocks t ∧ clocks ≤ 27 ∧
      Ready E t p z d ss (v::vs) (es++opening f.mate v) m k ∧
      Keep E s t ∧ t.reg 18 = word b (if halt f v then 0 else 1) := by
  have test : s.reg 27 ≠ word b 0 := by rw [rep.1];exact nz (roleBound v).1 ((roleBound v).2.trans_lt (by omega))
  obtain ⟨got,keep,op,val⟩ := h.pushNode space rep
  obtain ⟨written,fr⟩ := got.saveEvent (by have := open_pos f v;omega) op val
  let q := execute save (execute push s)
  have chk : q.reg 29 = word b (leaf f v).toNat := rep.2.2
  rw [opens] at high ⊢
  cases hl : leaf f v with
  | false =>
    have done : halt f v = false := by
      rcases v with ⟨_,_⟩|⟨_|_,_⟩ <;> first | rfl | exact hl
    have no : q.reg 29 = word b 0 := by rw [chk,hl];rfl
    simp only [done,Bool.false_eq_true,ite_false]
    exact ⟨q,15,.yes test (.seq (block_exec _ _) (.seq (block_exec _ _) (.no no .skip))),
      by decide,written,keep.join fr,live⟩
  | true =>
    have yes : q.reg 29 ≠ word b 0 := by
      rw [chk,hl];exact nz (by decide) (by change 1 < 2^b;omega)
    have hi : d+2*((es++[openTag v]).length+1)<2^b := by
      simp [hl] at high
      simp only [List.length_append,List.length_singleton];omega
    obtain ⟨w,n,he,hn,hk,stable,endFlag⟩ := written.leafCase (v:=v) hw hi rep.1 rep.2.1 live hl
    simp only [List.append_assoc,List.singleton_append] at hk
    simp only [ite_true]
    refine ⟨w,_,.yes test (.seq (block_exec _ _) (.seq (block_exec _ _) (.yes yes he))),
      ?_,hk,(keep.join fr).join stable,endFlag⟩
    rw [show push.length=7 from rfl,show save.length=5 from rfl];omega

end WMI.Search.Emit

