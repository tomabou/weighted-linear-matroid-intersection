import WMI.PackedWalk

/-!
# Runtime block sizes and node enumeration

Matrix size is not a code-generation parameter. Each transform stage computes
all suffix sizes from its two runtime depth counters, then enumerates one
node per loop iteration in prefix order.
-/
namespace WMI.Packed.Walk

open WMI.RAM
variable {b : ℕ} {s t : State b}

/-- Load a fixed seed dimension, use a runtime exponent, return one
program-derived word. The destination is chosen among scratch registers
by the calling code, not extracted from input memory. -/
def powInto (a : ℕ) (idx dst : Reg) : Cmd :=
  .seq (block [.lit 66 a,.mov 67 idx]) (.seq power (.op (.mov dst 68)))

theorem powInto_saves (a : ℕ) (idx dst z : Reg)
    (h0 : z ≠ dst) (h1 : z ≠ 66) (h2 : z ≠ 67) (h3 : z ≠ 68) (h4 : z ≠ 69) :
    Rows.saves z (powInto a idx dst) = true := by
  simp [powInto,power,powerLoop,strides,block,Rows.saves,Rows.silent,h0,h1,h2,h3,h4]

theorem powInto_exec (a n : ℕ) (idx dst : Reg) (hz : idx ≠ 66)
    (hi : s.reg idx = word b n) (hn : n < 2^b) :
    ∃ t, Exec (powInto a idx dst) s (6+4*n) t ∧
      t.reg dst = word b (a^n) ∧ t.mem = s.mem := by
  let v := execute [.lit 66 a,.mov 67 idx] s
  have hv : v.reg 67 = word b n := by
    change (s.put 66 (word b a)).reg idx = _
    rwa [State.put_ne _ _ hz]
  obtain ⟨u,he,_,hr,hm⟩ := power_exec (s:=v) (a:=a) (by
    change (s.put 66 (word b a)).reg 66 = _
    simp) hv hn
  refine ⟨(Op.mov dst 68).exec u,?_,by simpa [Op.exec],hm⟩
  rw [show 6+4*n = ([Op.lit 66 a,.mov 67 idx]).length+((3+4*n)+1) by simp; omega]
  exact .seq (block_exec _ _) (.seq he .op)

/-- Departure dimensions: r70 = node count (active prefix), r71..r73
= suffix lane-vector lengths for the two factors and the product. -/
structure Geometry (s : State b) (r α β γ d e : ℕ) : Prop where
  nodes : s.reg 70 = word b (r^d)
  left : s.reg 71 = word b (α^e)
  right : s.reg 72 = word b (β^e)
  out : s.reg 73 = word b (γ^e)

def sizes (r α β γ : ℕ) : Cmd :=
  .seq (powInto r 60 70) (.seq (powInto α 61 71)
    (.seq (powInto β 61 72) (powInto γ 61 73)))

theorem sizes_preserves (r α β γ : ℕ) : Preserves (sizes r α β γ) := by
  unfold Preserves sizes
  simp only [Rows.saves]
  exact ⟨rfl,rfl,rfl⟩

theorem sizes_exec (r α β γ : ℕ) {d e : ℕ} (h : Depth s d e) (fit : d+e < 2^b) :
    ∃ t, Exec (sizes r α β γ) s (24+4*d+12*e) t ∧ Geometry t r α β γ d e ∧
      Depth t d e ∧ t.mem = s.mem := by
  obtain ⟨p,ep,hp,mp⟩ := powInto_exec r d 60 70 (by decide) h.pre (by omega)
  have pe : p.reg 61 = word b e := (Rows.saved ep 61 rfl).trans h.post
  obtain ⟨q,eq,hq,mq⟩ := powInto_exec α e 61 71 (by decide) pe (by omega)
  have qe : q.reg 61 = word b e := (Rows.saved eq 61 rfl).trans pe
  obtain ⟨u,eu,hu,mu⟩ := powInto_exec β e 61 72 (by decide) qe (by omega)
  have ue : u.reg 61 = word b e := (Rows.saved eu 61 rfl).trans qe
  obtain ⟨v,ev,hv,mv⟩ := powInto_exec γ e 61 73 (by decide) ue (by omega)
  have he : Exec (sizes r α β γ) s (24+4*d+12*e) v := by
    rw [show 24+4*d+12*e=(6+4*d)+((6+4*e)+((6+4*e)+(6+4*e))) by omega]
    exact .seq ep (.seq eq (.seq eu ev))
  exact ⟨v,he,
    ⟨(Rows.saved ev 70 rfl).trans ((Rows.saved eu 70 rfl).trans ((Rows.saved eq 70 rfl).trans hp)),
      (Rows.saved ev 71 rfl).trans ((Rows.saved eu 71 rfl).trans hq),
      (Rows.saved ev 72 rfl).trans hu,hv⟩,
    h.frame he (sizes_preserves r α β γ),mv.trans (mu.trans (mq.trans mp))⟩

/-- Given r70 = number of nodes left, r74 counts the prefix and r75
supplies one. These never alias the depth counters or the block emitters. -/
structure NodeCursor (s : State b) (i n : ℕ) : Prop where
  count : s.reg 70 = word b n
  index : s.reg 74 = word b i
  one : s.reg 75 = word b 1

def NodePreserves (node : Cmd) : Prop :=
  Rows.saves 70 node = true ∧ Rows.saves 74 node = true ∧ Rows.saves 75 node = true

private theorem NodeCursor.frame {node : Cmd} {i n l : ℕ} (h : NodeCursor s i n)
    (e : Exec node s l t) (p : NodePreserves node) : NodeCursor t i n :=
  ⟨(Rows.saved e 70 p.1).trans h.count,
    (Rows.saved e 74 p.2.1).trans h.index,
    (Rows.saved e 75 p.2.2).trans h.one⟩

def advanceNode : List Op := [.alu .add 74 74 75,.alu .sub 70 70 75]
def nodesLoop (node : Cmd) := Cmd.loop 70 (.seq node (block advanceNode))
def nodes (node : Cmd) := Cmd.seq (block [.lit 74 0,.lit 75 1]) (nodesLoop node)

def nodeToll (node : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | i, n+1 => node i + 4 + nodeToll node (i+1) n

theorem nodeToll_le (cost : ℕ → ℕ) (C i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → cost j ≤ C) :
    nodeToll cost i n ≤ 1+(C+4)*n := by
  induction n generalizing i with
  | zero => simp [nodeToll]
  | succ n ih =>
    have hi := h i (Nat.le_refl _) (by omega)
    have ht := ih (i+1) fun j hj hk => h j (by omega) (by omega)
    rw [nodeToll,Nat.mul_succ]
    omega

/-- The node invariant is insensitive to the three reserved loop registers. -/
def NodeStable (P : ℕ → State b → Prop) : Prop :=
  ∀ i s t, s.mem = t.mem →
    (∀ z : Reg, z ≠ 70 → z ≠ 74 → z ≠ 75 → s.reg z = t.reg z) →
    P i s → P i t

private theorem nodesLoop_exec (node : Cmd) (hs : NodePreserves node) (cost : ℕ → ℕ)
    (P : ℕ → State b → Prop) (hP : NodeStable P)
    (next : ∀ j v rem, j+rem < 2^b → 0 < rem → NodeCursor v j rem → P j v →
      ∃ w k, Exec node v k w ∧ k ≤ cost j ∧ P (j+1) w)
    {i n : ℕ} (h : NodeCursor s i n) (hp : P i s) (fit : i+n < 2^b) :
    ∃ t k, Exec (nodesLoop node) s k t ∧ k ≤ nodeToll cost i n ∧
      NodeCursor t (i+n) 0 ∧ P (i+n) t := by
  induction n generalizing s i with
  | zero => exact ⟨s,1,.stop h.count,by simp [nodeToll],h,hp⟩
  | succ n ih =>
    obtain ⟨t,k,ht,hkc,htp⟩ := next i s (n+1) fit (by omega) h hp
    have hh := h.frame ht hs
    let u := execute advanceNode t
    have hu : NodeCursor u (i+1) n := ⟨by
      change Bin.eval .sub (t.reg 70) (t.reg 75) = _
      rw [hh.count,hh.one,wSub (by omega) (by omega)]
      rfl,by
      change Bin.eval .add (t.reg 74) (t.reg 75) = _
      rw [hh.index,hh.one,wAdd],hh.one⟩
    have hup : P (i+1) u := hP _ t u rfl
      (by intro z h0 h1 _; simp [u,advanceNode,Op.exec,State.put_ne,h0,h1]) htp
    obtain ⟨v,l,hv,hl,hCur,hVp⟩ := ih hu hup (by omega)
    have ex : Exec (nodesLoop node) s (1+(k+advanceNode.length)+1+l) v :=
      .more (h.count ▸ wNonzero (by omega) (by omega)) (.seq ht (block_exec _ _)) hv
    exact ⟨v,_,ex,by simp only [nodeToll,advanceNode,List.length_cons,List.length_nil]; omega,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hCur,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hVp⟩

theorem nodes_exec (node : Cmd) (hs : NodePreserves node) (cost : ℕ → ℕ)
    (P : ℕ → State b → Prop) (hP : NodeStable P)
    (next : ∀ j v rem, j+rem < 2^b → 0 < rem → NodeCursor v j rem → P j v →
      ∃ w k, Exec node v k w ∧ k ≤ cost j ∧ P (j+1) w)
    {n : ℕ} (h : s.reg 70 = word b n) (hp : P 0 s) (fit : n < 2^b) :
    ∃ t k, Exec (nodes node) s k t ∧ k ≤ 2+nodeToll cost 0 n ∧
      NodeCursor t n 0 ∧ P n t := by
  let v := execute [.lit 74 0,.lit 75 1] s
  have hv : NodeCursor v 0 n := ⟨h,rfl,rfl⟩
  have hvp : P 0 v := hP _ s v rfl
    (by intro z _ h1 h2; simp [v,Op.exec,State.put_ne,h1,h2]) hp
  obtain ⟨t,k,he,hc,hCur,hP'⟩ := nodesLoop_exec node hs cost P hP next hv hvp (by simpa using fit)
  exact ⟨t,2+k,.seq (block_exec _ _) he,by omega,by simpa using hCur,by simpa using hP'⟩

private theorem boundedNodesLoop_exec (node : Cmd) (hs : NodePreserves node) (cost : ℕ → ℕ)
    (P : ℕ → State b → Prop) (hP : NodeStable P) (total : ℕ)
    (next : ∀ j v rem, j+rem = total → j+rem < 2^b → 0 < rem → NodeCursor v j rem → P j v →
      ∃ w k, Exec node v k w ∧ k ≤ cost j ∧ P (j+1) w)
    {i n : ℕ} (h : NodeCursor s i n) (hp : P i s) (fit : i+n < 2^b) (htot : i+n = total) :
    ∃ t k, Exec (nodesLoop node) s k t ∧ k ≤ nodeToll cost i n ∧
      NodeCursor t (i+n) 0 ∧ P (i+n) t := by
  induction n generalizing s i with
  | zero => exact ⟨s,1,.stop h.count,by simp [nodeToll],h,hp⟩
  | succ n ih =>
    obtain ⟨t,k,ht,hkc,htp⟩ := next i s (n+1) htot fit (by omega) h hp
    have hh := h.frame ht hs
    let u := execute advanceNode t
    have hu : NodeCursor u (i+1) n := ⟨by
      change Bin.eval .sub (t.reg 70) (t.reg 75) = _
      rw [hh.count,hh.one,wSub (by omega) (by omega)]
      rfl,by
      change Bin.eval .add (t.reg 74) (t.reg 75) = _
      rw [hh.index,hh.one,wAdd],hh.one⟩
    have hup : P (i+1) u := hP _ t u rfl
      (by intro z h0 h1 _; simp [u,advanceNode,Op.exec,State.put_ne,h0,h1]) htp
    obtain ⟨v,l,hv,hl,hCur,hVp⟩ := ih hu hup (by omega) (by omega)
    have ex : Exec (nodesLoop node) s (1+(k+advanceNode.length)+1+l) v :=
      .more (h.count ▸ wNonzero (by omega) (by omega)) (.seq ht (block_exec _ _)) hv
    exact ⟨v,_,ex,by simp only [nodeToll,advanceNode,List.length_cons,List.length_nil]; omega,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hCur,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hVp⟩

theorem boundedNodes_exec (node : Cmd) (hs : NodePreserves node) (cost : ℕ → ℕ)
    (P : ℕ → State b → Prop) (hP : NodeStable P) (total : ℕ)
    (next : ∀ j v rem, j+rem = total → j+rem < 2^b → 0 < rem → NodeCursor v j rem → P j v →
      ∃ w k, Exec node v k w ∧ k ≤ cost j ∧ P (j+1) w)
    {n : ℕ} (h : s.reg 70 = word b n) (hp : P 0 s) (fit : n < 2^b) (htot : n = total) :
    ∃ t k, Exec (nodes node) s k t ∧ k ≤ 2+nodeToll cost 0 n ∧
      NodeCursor t n 0 ∧ P n t := by
  let v := execute [.lit 74 0,.lit 75 1] s
  have hv : NodeCursor v 0 n := ⟨h,rfl,rfl⟩
  have hvp : P 0 v := hP _ s v rfl
    (by intro z _ h1 h2; simp [v,Op.exec,State.put_ne,h1,h2]) hp
  obtain ⟨t,k,he,hc,hCur,hP'⟩ := boundedNodesLoop_exec node hs cost P hP total next hv hvp (by simpa using fit) (by simpa using htot)
  exact ⟨t,2+k,.seq (block_exec _ _) he,by omega,by simpa using hCur,by simpa using hP'⟩

end WMI.Packed.Walk

