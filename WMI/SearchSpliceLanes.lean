import WMI.SearchSpliceABI

/-! # Reading one physical stripe without testing empty lanes -/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}

def names (C : Slots b) (j : ℕ) (xs : List ℕ) :=
  xs.map (fun i => Token.cross (C.node (j*C.L+i)))

def Named (C : Slots b) (j : ℕ) (xs : List ℕ) :=
  ∀ i ∈ xs, ∃ x ∈ C.cols, C.chunk x = j ∧ (C.lane x).val = i

structure Stripe (C : Slots b) (s : State b) (tableBase j k : ℕ) : Prop where
  base : s.reg 81 = word b (tableBase+2*(j*C.L))
  todo : s.reg 82 = word b k

theorem written_same (mem : t.mem=s.mem) (h : Lanes.Written s p xs) :
    Lanes.Written t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons j xs ih => rw [Lanes.Written,mem];exact ⟨h.1,ih h.2⟩

theorem columns.same (mem : t.mem=s.mem) (h : columns C s tableBase) :
    columns C t tableBase := by
  intro x hx
  rw [mem];exact h x hx

theorem done_same (mem : t.mem=s.mem) (h : Done y s out tokens) :
    Done y t out tokens :=
  ⟨written_same mem h.1,fun z hz => by rw [mem];exact h.2 z hz⟩

theorem done_pre (mem : t.mem=s.mem) (h : Done t y out tokens) :
    Done s y out tokens :=
  ⟨h.1,fun z hz => by rw [← mem];exact h.2 z hz⟩

theorem transfer {tokens' : List ℕ} {q p d : ℕ} (h : Ready C s tableBase src n out ptr count xs)
    (mem : t.mem=s.mem) (hx : xs = ys ++ tokens') (state : Ports C t tableBase p q out
      (ptr+ys.length) d) :
    Ready C t tableBase p q out (ptr+ys.length) d tokens' := by
  have rem (src : ℕ) (l : List ℕ) (h' : Lanes.Written s src (l++tokens')) :
      Lanes.Written s (src+l.length) tokens' := by
    induction l generalizing src with
    | nil => exact h'
    | cons a l ih =>
      rw [List.length_cons,show src+(l.length+1) = src+1+l.length by omega]
      exact ih _ h'.2
  have gap := h.gap
  rw [hx,List.length_append] at gap
  exact ⟨state,written_same mem (rem _ _ (hx ▸ h.data)),h.table.same mem,h.low,
    by omega,h.fit,h.stripes⟩

theorem one_lane (h : Ready C s tableBase src n out ptr count (i::xs))
    (whereAt : Stripe C s tableBase j k) (who : ∃ x ∈ C.cols, C.chunk x = j ∧ (C.lane x).val=i)
    (num : s.reg 83 = word b (q+1)) (small : q+1 < 2^b) (fit : out+2 < 2^b) :
    let t := execute emit s
    Done s t out [.cross (C.node (j*C.L+i))] ∧
    Ready C t tableBase src n (out+2) (ptr+1) (count+1) xs ∧
    Stripe C t tableBase j k ∧ t.reg 83 = word b q := by
  intro t
  let y := execute loadLane s
  have input : y.reg 78 = word b (ptr+1) := by
    change Bin.eval .add (s.reg 78) (s.reg 79) = _
    rw [h.input,h.one,Parser.add]
  have now : Ready C y tableBase src n out (ptr+1) count xs :=
    transfer (ys:=[i]) h rfl rfl ⟨h.upper,h.left,h.dest,h.base,h.k,h.width,input,h.one,h.written⟩
  have addr : Bin.eval .add (s.reg 81)
      (Bin.eval .add (s.mem (s.reg 78)) (s.mem (s.reg 78))) =
      word b (tableBase+2*(j*C.L+i)) := by
    rw [whereAt.base,h.input,h.data.1,Parser.add,Parser.add];congr 1;omega
  have eq : y.reg 84 = word b (tag (.cross (C.node (j*C.L+i)))).1 ∧
      y.reg 85 = word b (tag (.cross (C.node (j*C.L+i)))).2 := by
    change s.mem (Bin.eval .add (s.reg 81)
      (Bin.eval .add (s.mem (s.reg 78)) (s.mem (s.reg 78)))) = _ ∧
      s.mem (Bin.eval .add (Bin.eval .add (s.reg 81)
        (Bin.eval .add (s.mem (s.reg 78)) (s.mem (s.reg 78)))) (s.reg 79)) = _
    rw [addr,h.one,Parser.add]
    obtain ⟨x,hx,rfl,rfl⟩ := who
    rw [C.inverse _ hx];exact h.table x hx
  obtain ⟨done,rdy⟩ := now.push (tok:=.cross _) fit eq.1 eq.2
  let z := execute push y
  have same : t.mem=z.mem := rfl
  refine ⟨done_pre (t:=y) rfl (done_same same done),?_,⟨whereAt.base,whereAt.todo⟩,?_⟩
  · exact ⟨⟨rdy.upper,rdy.left,rdy.dest,rdy.base,rdy.k,rdy.width,rdy.input,rdy.one,rdy.written⟩,
      written_same same rdy.data,rdy.table.same same,rdy.low,rdy.gap,rdy.fit,rdy.stripes⟩
  · change Bin.eval .sub (s.reg 83) (s.reg 79) = _
    rw [num,h.one,Parser.sub (by omega) small,Nat.add_sub_cancel]

theorem fill (h : Ready C s tableBase src n out ptr count (xs++ys))
    (whereAt : Stripe C s tableBase j k) (named : Named C j xs)
    (num : s.reg 83 = word b xs.length) (fit : out+2*xs.length < 2^b) :
    ∃ t, Exec lanes s (15*xs.length+1) t ∧ Done s t out (names C j xs) ∧
      Ready C t tableBase src n (out+2*xs.length) (ptr+xs.length) (count+xs.length) ys ∧
      Stripe C t tableBase j k := by
  induction xs generalizing s out ptr count with
  | nil => exact ⟨s,.stop num,⟨trivial,fun _ _ => rfl⟩,h,whereAt⟩
  | cons i xs ih =>
    rw [List.length_cons] at num fit ⊢
    have flag : s.reg 83 ≠ word b 0 := by rw [num];exact Emit.nz (by omega) (by omega)
    obtain ⟨done,ready,at',ct⟩ := one_lane h whereAt (named i (List.mem_cons_self ..))
      num (by omega) (by omega)
    obtain ⟨t,loop,written,final,place⟩ :=
      ih ready at' (fun z hz => named _ (List.mem_cons_of_mem _ hz)) ct (by omega)
    refine ⟨t,?_,done.join written (by simp;omega),?_,place⟩
    · rw [show 15*(xs.length+1)+1 = 1+emit.length+1+(15*xs.length+1)
        by rw [show emit.length=13 from rfl];omega]
      exact .more flag (block_exec _ _) loop
    · rw [show out+2*(xs.length+1)=out+2+2*xs.length by omega,
        show ptr+(xs.length+1)=ptr+1+xs.length by omega,
        show count+(xs.length+1)=count+1+xs.length by omega]
      exact final

end WMI.Search.Splice
