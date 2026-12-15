import WMI.SearchAtomControl

/-! # Uniform execution of the discovery loop for mixed call streams -/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}


structure Input (J : Job) (s : State b) (p d : ℕ) (desc : Node → Mode)
    (ts : List Token) : Prop where
  stream : Lanes.Written s p (words tag ts)
  headers : ∀ x ∈ ts, Entry J s desc x
  base : J.a+32*J.n ≤ J.z
  fits : p+2*ts.length ≤ J.z
  gap : J.z+8*J.n ≤ d
  fit : d < 2^b

variable {x : Token}

theorem Input.tail (h : Input J s p d desc (x::ts))
    (out : Out J s t d xs) (fit : d+2*xs.length < 2^b) :
    Input J t (p+2) (d+2*xs.length) desc ts := by
  have gap := h.gap
  have room := h.fits
  rw [List.length_cons] at room
  have fr := out.prior gap
  refine ⟨write_frame (s:=s) h.stream.2.2 (by rw [words_length];omega) ?_,
    (fun v hv => (h.headers v (List.mem_cons_of_mem _ hv)).frame h.base (by omega) fr),
    h.base,by omega,by omega,fit⟩
  intro u _ hu
  rw [words_length] at hu
  exact fr _ (by omega)

theorem next (h : Ready J s p (x::ts).length d c m)
    (stream : Input J s p d desc (x::ts))
    (fit : d + 2*(scan (term rows desc x) m).1.length < 2^b) :
    let z := scan (term rows desc x) m
    ∃ t k, Exec (body rows) s k t ∧ k ≤ 107 ∧ Out J s t d z.1 ∧
      Ready J t (p+2) ts.length (d+2*z.1.length) (c+z.1.length) z.2 := by
  have cap := h.fit
  have gap := h.gap
  have room := stream.fits
  rw [List.length_cons] at room
  let u := execute read s
  have mark : u.reg 8 = word b (tag x).1 := by
    change s.mem (s.reg 0) = _
    rw [h.read];exact stream.stream.1
  have now : Live J u (p+2) ts.length d c (tag x).2 m := by
    refine ⟨⟨⟨?_,?_,h.dest,h.count,h.base,h.marks,h.one⟩,
      h.data,h.widthOK,h.gap,h.fit⟩,?_⟩
    · change Bin.eval .add (Bin.eval .add (s.reg 0) (s.reg 6)) (s.reg 6) = _
      rw [h.read,h.one,Parser.add,Parser.add]
    · change Bin.eval .sub (s.reg 1) (s.reg 6) = _
      rw [h.left,h.one,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
    · change s.mem (Bin.eval .add (s.reg 0) (s.reg 6)) = _
      rw [h.read,h.one,Parser.add];exact stream.stream.2.1
  have entry := (stream.headers x (List.mem_cons_self ..)).frame (t:=u)
    stream.base (by omega) (fun _ _ => rfl)
  obtain ⟨t,k,ex,cost,out,post⟩ := step now mark rfl entry fit
  refine ⟨t,_,.seq (block_exec _ _) ex,?_,out.before (fun _ _ => rfl),post⟩
  change 7+k ≤ _
  omega

theorem loop_exec (h : Ready J s p ts.length d c m) (data : Input J s p d desc ts)
    (fit : d + 2*(discover rows desc ts m).1.length < 2^b) :
    let z := discover rows desc ts m
    ∃ t k, Exec (loop rows) s k t ∧ k ≤ 109*ts.length+1 ∧ Out J s t d z.1 ∧
      Ready J t (p+2*ts.length) 0 (d+2*z.1.length) (c+z.1.length) z.2 := by
  induction ts generalizing s p d c m with
  | nil => exact ⟨s,1,.stop h.left,by simp,⟨trivial,fun _ _ _ => rfl⟩,h⟩
  | cons x xs ih =>
    have cap := h.fit
    have gap := h.gap
    have room := data.fits
    rw [List.length_cons] at room
    have cont : s.reg 1 ≠ word b 0 := by
      rw [h.left,List.length_cons];exact Emit.nz (by omega) (by omega)
    simp only [discover,forest,scan,List.length_append,List.length_cons] at fit ⊢
    obtain ⟨u,j,go,le,out,post⟩ := next (rows:=rows) h data (by omega)
    obtain ⟨t,k,ex,cost,wrt,done⟩ := ih post (data.tail out post.fit) (by
      unfold discover;omega)
    refine ⟨t,_,.more cont go ex,by omega,out.seq wrt gap post.fit,?_⟩
    rw [show p+2*(xs.length+1) = p+2+2*xs.length by omega,Nat.mul_add,
      ← Nat.add_assoc d,← Nat.add_assoc c]
    exact done

structure Args (J : Job) (s : State b) (p d : ℕ) (desc : Node → Mode)
    (ts : List Token) (m : Seen) : Prop extends Input J s p d desc ts where
  cursor : s.reg 0 = word b p
  left : s.reg 1 = word b ts.length
  dest : s.reg 2 = word b d
  db : s.reg 4 = word b J.a
  marks : s.reg 5 = word b J.z
  data : Marks J s m
  widthOK : 30 < 2^b
  room : d+10*ts.length < 2^b

theorem exec (h : Args J s p d desc ts m) (rows : Bool) :
    let z := discover rows desc ts m
    ∃ t k, Exec (code rows) s k t ∧ k ≤ 109*ts.length+3 ∧ Out J s t d z.1 ∧
      (t.reg 3).val = z.1.length ∧ Marks J t z.2 := by
  let u := execute [.lit 3 0,.lit 6 1] s
  have ready : Ready J u p ts.length d 0 m :=
    ⟨⟨h.cursor,h.left,h.dest,rfl,h.db,h.marks,rfl⟩,h.data,h.widthOK,h.gap,h.fit⟩
  have input : Input J u p d desc ts := by
    refine ⟨written_same (s:=s) rfl h.stream,?_,h.base,h.fits,h.gap,h.fit⟩
    intro x hx
    exact (h.headers x hx).frame h.base (by have := h.gap;have := h.fit;omega)
      (fun _ _ => rfl)
  have cap := h.room
  have upper := bound rows desc ts m
  obtain ⟨t,k,go,le,out,post⟩ := loop_exec (rows:=rows) ready input (by omega)
  refine ⟨t,_,.seq (block_exec _ _) go,?_,out.before (fun _ _ => rfl),?_,post.data⟩
  · change 2+k ≤ _
    omega
  · rw [post.count,Nat.zero_add,word_exact (by omega)]

theorem program (h : Args J s p d desc ts m) (rows : Bool) (text : (code rows).span < 2^b) :
    let z := discover rows desc ts m
    ∃ t k, run (compile (code rows)) k (word b 0) s = some t ∧
      k ≤ 109*ts.length+4 ∧ Out J s t d z.1 ∧
      (t.reg 3).val = z.1.length ∧ Marks J t z.2 := by
  obtain ⟨t,k,go,le,out,post⟩ := exec h rows
  exact ⟨t,_,go.run_compile text,by omega,out,post⟩

end WMI.Search.Atom
