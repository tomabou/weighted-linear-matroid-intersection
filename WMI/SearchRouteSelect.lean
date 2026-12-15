import WMI.SearchRoutePull

/-! # Execution of a projected child input, including the final delimiter -/
namespace WMI.Search.RouteRAM.Pull
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}

variable {rank : Node → ℕ} {cut : ℕ}


theorem Item.frame {d' : ℕ} (h : Item s a d rank x)
    (fit : d < 2^b) (hd : d ≤ d')
    (fr : ∀ z : Word b, z.val < d → t.mem z=s.mem z) : Item t a d' rank x := by
  cases x with
  | keep => trivial
  | plain v | cross v =>
    obtain ⟨lo,eq⟩ := h
    refine ⟨by omega,?_⟩
    rwa [fr _ (by rw [word_exact (lo.trans fit)];exact lo)]

theorem push (h : Ready s p a cut d c i rank (x::xs))
    (room : d+2*(front rank cut i x).length < 2^b) :
    let es := front rank cut i x
    ∃ t k, Exec (.seq (block read) (.branch 11 choose .skip)) s k t ∧ k ≤ 26 ∧
      Output s t d es ∧ Ports t (p+2) xs.length a cut (d+2*es.length) (c+es.length) i := by
  have key := h.keys x (List.mem_cons_self ..)
  cases x with
  | keep e =>
    obtain ⟨post,_,_,flag⟩ := h.fetch
    rw [ite_eq_right (by have := Parser.kind_le e;simp only [tag];omega)] at flag
    exact ⟨_,_,.seq (block_exec _ _) (.no flag .skip),by decide,
      ⟨trivial,fun _ _ => rfl⟩,post⟩
  | plain v | cross v =>
    refine node (v:=v) h key rfl ?_ rfl room
    rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;> simp [tag,Emit.knd]

theorem step (h : Ready s p a cut d c i rank (x::xs))
    (room : d+2*(front rank cut i x).length < 2^b) :
    let es := front rank cut i x
    ∃ t k, Exec body s k t ∧ k ≤ 27 ∧ Output s t d es ∧
      Ready t (p+2) a cut (d+2*es.length) (c+es.length) (i+1) rank xs := by
  obtain ⟨v,k,ex,le,out,port⟩ := push h room
  let t := (Op.alu .add 7 7 6).exec v
  have result := out.after (u:=t) rfl
  have fit := h.fit
  have gap := h.room
  rw [List.length_cons] at gap
  cases ex with
  | seq pre act =>
    refine ⟨t,_,.seq pre (.seq act .op),by omega,result,
      ⟨⟨⟨port.input,port.left,port.table,port.splitAt,port.dest,port.count,port.one,?_,port.zero⟩,
        fun y hy => (h.keys y (List.mem_cons_of_mem _ hy)).frame fit (by omega)
          (fun z hz => result.2 z (.inl hz)),h.cutSmall,h.width,room⟩,
        write_frame (s:=s) h.tape.2.2 (by rw [words_length];omega) ?_,by omega⟩⟩
    · change Bin.eval .add (v.reg 7) (v.reg 6) = _
      rw [port.index,port.one,Parser.add]
    · intro z _ hz
      rw [words_length] at hz
      exact result.2 z (.inl (by omega))

theorem decompose (rank : Node → ℕ) (cut i : ℕ) (x : Token) (xs : List Token) :
    pull (active rank cut) i (x::xs) =
      front rank cut i x ++ pull (active rank cut) (i+1) xs := by
  rw [pull,front]
  split <;> rfl

theorem loop (h : Ready s p a cut d c i rank xs)
    (room : d+2*(pull (active rank cut) i xs).length < 2^b) :
    let es := pull (active rank cut) i xs
    ∃ t k, Exec (.seq walk (block (record 10 7))) s k t ∧ k ≤ 29*xs.length+6 ∧
      Output s t d es ∧ t.reg 5=word b (c+es.length) := by
  induction xs generalizing i s p d c with
  | nil =>
    obtain ⟨done,post⟩ := h.push (x:=.keep (.marker i)) 10 7 (by decide) h.zero h.index room
    exact ⟨_,_,.seq (.stop h.left) (block_exec _ _),by decide,done,post.count⟩
  | cons x xs ih =>
    have more : s.reg 1 ≠ word b 0 := by
      have fit := h.fit
      have gap := h.room
      rw [List.length_cons] at gap
      rw [h.left,List.length_cons];exact Emit.nz (by omega) (by omega)
    rw [decompose,List.length_append] at room
    obtain ⟨u,k,ex,le,out,post⟩ := step h (by omega)
    obtain ⟨t,j,go,price,rest,cnt⟩ := ih post (by omega)
    cases go with
    | seq body finish =>
      rw [decompose,List.length_cons]
      refine ⟨t,_,.seq (.more more ex body) finish,by omega,out.seq rest post.fit,?_⟩
      rw [List.length_append,cnt,Nat.add_assoc]

structure Args (s : State b) (p a cut d : ℕ) (rank : Node → ℕ) (xs : List Token) : Prop where
  src : s.reg 0=word b p
  count : s.reg 1=word b xs.length
  ranks : s.reg 2=word b a
  limit : s.reg 3=word b cut
  dest : s.reg 4=word b d
  keys : ∀ x ∈ xs, Item s a d rank x
  cutSmall : cut < 2^b
  width : 30 < 2^b
  room : p+2*xs.length ≤ d
  fit : d+2*(2*xs.length+1) < 2^b
  data : Lanes.Written s p (words tag xs)

theorem exec (h : Args s p a cut d rank xs) :
    let es := pull (active rank cut) 0 xs
    ∃ t k, Exec code s k t ∧ k ≤ 29*xs.length+10 ∧
      Output s t d es ∧ (t.reg 5).val=2*xs.countP (active rank cut)+1 ∧
      (t.reg 5).val=es.length := by
  let u := execute init s
  have fit := h.fit
  have ready : Ready u p a cut d 0 0 rank xs :=
    ⟨⟨⟨h.src,h.count,h.ranks,h.limit,h.dest,rfl,rfl,rfl,rfl⟩,
      fun x hx => (h.keys x hx).frame (by omega) le_rfl (fun _ _ => rfl),
      h.cutSmall,h.width,by omega⟩,written_same (s:=s) rfl h.data,h.room⟩
  have bound := List.countP_le_length (p:=active rank cut) (l:=xs)
  obtain ⟨t,k,go,price,out,count⟩ := loop ready (by rw [pull_len];omega)
  refine ⟨t,_,.seq (block_exec _ _) go,?_,out.before rfl,?_⟩
  · change 4+k ≤ _;omega
  · rw [count,Nat.zero_add,pull_len,word_exact (by omega)];exact ⟨rfl,rfl⟩

theorem preserve (run : Exec code s k t) (j : Reg) (lo : 13 ≤ j.val) :
    t.reg j=s.reg j := by
  have ne (i : Reg) (h : i.val<13) : j ≠ i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [code,init,walk,body,read,choose,select,send,record,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.RouteRAM.Pull
