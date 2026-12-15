import WMI.StepTransposeMask

/-! The within-plane row-pair sweep, with a verified prefix invariant.
Rows are words at arbitrary fixed positive stride, so the sweep does
not write any adjacent plane, another tile, or controller metadata. -/
namespace WMI.StepTranspose
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b H h base stride : ℕ} {s t : State b}

def addr (b base stride row : ℕ) := word b (base+row*stride)

structure TileRoom (b base stride L : ℕ) : Prop where
  stridePos : 0<stride
  fit : base+L*stride≤2^b
  lanes : L≤b

theorem TileRoom.valid {L row : ℕ} (R : TileRoom b base stride L) (hr : row<L) :
    base+row*stride < 2^b := by
  have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at h
  have := R.stridePos
  have := R.fit
  omega

theorem TileRoom.addr_inj {L i j : ℕ} (R : TileRoom b base stride L) (hi : i<L) (hj : j<L)
    (e : addr b base stride i = addr b base stride j) : i=j := by
  have he := congrArg Fin.val e
  unfold addr at he
  rw [word_exact (R.valid hi),word_exact (R.valid hj)] at he
  exact Nat.eq_of_mul_eq_mul_right R.stridePos (by omega)

def owner (h r : ℕ) := if r.testBit h then toggle h r else r

theorem owner_zero (h r : ℕ) : (owner h r).testBit h = false := by
  unfold owner
  cases e : r.testBit h <;> simp [e,toggle_diff]

theorem owner_low {r h : ℕ} (lo : r.testBit h = false) : owner h r = r := by
  simp [owner,lo]

theorem owner_pair {r h : ℕ} (lo : r.testBit h = false) : owner h (toggle h r) = r := by
  have hi : (toggle h r).testBit h = true := by simp [toggle_diff,lo]
  simp [owner,hi,toggle_involutive]

theorem owner_lt {r H h : ℕ} (hr : r < 2^H) (hh : h < H) : owner h r < 2^H := by
  unfold owner; split <;> first | exact hr | exact toggle_lt hr hh

theorem owner_eq {r h p : ℕ} (eq : owner h r = p) : r=p ∨ r=toggle h p := by
  unfold owner at eq
  split at eq
  · exact Or.inr (by rw [← eq,toggle_involutive])
  · exact Or.inl eq

def read (s : State b) (base stride r j : ℕ) : Bool := bit (s.mem (addr b base stride r)) j

def stageValue (s : State b) (base stride h r j : ℕ) : Bool :=
  if r.testBit h = j.testBit h then read s base stride r j
  else read s base stride (toggle h r) (toggle h j)

def TileFrame (s t : State b) (base stride L : ℕ) : Prop :=
  ∀ a : Word b, (∀ r<L, a ≠ addr b base stride r) → t.mem a = s.mem a

def Prefix (s t : State b) (base stride L h p : ℕ) : Prop :=
  ∀ r<L, ∀ j<L, read t base stride r j =
    if owner h r < p then stageValue s base stride h r j else read s base stride r j

def pairAddr : List Op :=
  [.alu .mul 50 47 41,.alu .add 50 40 50,.alu .bxor 51 47 44,.alu .mul 51 51 41,
    .alu .add 51 40 51]

def testRow : Op := .alu .band 49 47 44
def act : Cmd := .seq (.op testRow)
  (.branch 49 .skip (.seq (block pairAddr) (block pair)))

def rowMove : List Op := [.alu .add 47 47 46,.alu .sub 48 48 46]
def rowBody : Cmd := .seq act (block rowMove)
def rowLoop : Cmd := .loop 48 rowBody
def rowBegin : List Op := [.lit 47 0,.mov 48 42]
def rows : Cmd := .seq (block rowBegin) rowLoop

structure RowArgs (s : State b) (base stride L h : ℕ) : Prop where
  base : s.reg 40 = word b base
  stride : s.reg 41 = word b stride
  size : s.reg 42 = word b L
  signal : Signals s h
  mask : MaskAt (s.reg 45) L h

theorem act_saves (z : Reg) (hz : z ≠ 49 ∧ (z.val<50 ∨ 55<z.val)) :
    Rows.saves z act = true := by
  have hn (d : Reg) (a : 50≤d.val) (b : d.val≤55) : z≠d := by intro eq; subst d; omega
  simp [act,testRow,pair,pairAddr,block,Rows.saves,Rows.silent,hz.1,
    hn 50 (by decide) (by decide),hn 51 (by decide) (by decide),hn 52 (by decide) (by decide),
    hn 53 (by decide) (by decide),hn 54 (by decide) (by decide),hn 55 (by decide) (by decide)]

def swapped (s : State b) (base stride h p : ℕ) : State b :=
  let a := addr b base stride p
  let c := addr b base stride (toggle h p)
  (s.write a (lowOut (s.mem a) (s.mem c) (s.reg 45) h)).write
    c (highOut (s.mem a) (s.mem c) (s.reg 45) h)

theorem act_exec {L p : ℕ} (A : RowArgs s base stride L h)
    (idx : s.reg 47 = word b p) (pfit : p < 2^b) (hs : 2^h < 2^b) :
    ∃ t, Exec act s (if p.testBit h then 3 else 17) t ∧
      t.mem = if p.testBit h then s.mem else (swapped s base stride h p).mem := by
  let u := testRow.exec s
  have test : u.reg 49 = word b (if p.testBit h then 2^h else 0) := by
    change Bin.eval .band (s.reg 47) (s.reg 44) = _
    rw [idx,A.signal.dyad,word_and_pow h p hs pfit]
  cases e : p.testBit h
  · let v := execute pairAddr u
    have a : v.reg 50 = addr b base stride p := by
      change Bin.eval .add (s.reg 40) (Bin.eval .mul (s.reg 47) (s.reg 41)) = _
      rw [A.base,A.stride,idx,wMul,wAdd]
      rfl
    have c : v.reg 51 = addr b base stride (toggle h p) := by
      change Bin.eval .add (s.reg 40) (Bin.eval .mul (Bin.eval .bxor (s.reg 47) (s.reg 44))
        (s.reg 41)) = _
      rw [A.base,A.stride,idx,A.signal.dyad]
      have hx : Bin.eval .bxor (word b p) (word b (2^h)) = word b (toggle h p) := by
        unfold Bin.eval
        rw [word_exact pfit,word_exact hs]
        rfl
      rw [hx,wMul,wAdd]
      rfl
    obtain ⟨exec,frame⟩ := pair_exec (s:=v) a c (show v.reg 45=s.reg 45 from rfl) A.signal.dyad
    exact ⟨execute pair v,.seq .op (.no (by simpa [e] using test) (.seq (block_exec _ _) exec)),frame⟩
  · have nz : u.reg 49 ≠ word b 0 := by
      rw [test,e]
      exact wNonzero hs (Nat.two_pow_pos h)
    exact ⟨u,.seq .op (.yes nz .skip),rfl⟩

theorem swap_frame (_R : TileRoom b base stride (2^H)) (hh : h<H) {p : ℕ} (hp : p<2^H) :
    TileFrame s (swapped s base stride h p) base stride (2^H) := by
  intro a ne
  unfold swapped
  rw [State.write_ne _ _ (ne _ (toggle_lt hp hh)),State.write_ne _ _ (ne _ hp)]

theorem swap_prefix {o : State b} (R : TileRoom b base stride (2^H)) (hh : h<H) {p : ℕ}
    (hp : p < 2^H) (lo : p.testBit h = false)
    (M : MaskAt (s.reg 45) (2^H) h) (old : Prefix o s base stride (2^H) h p) :
    Prefix o (swapped s base stride h p) base stride (2^H) h (p+1) := by
  have p'fit := toggle_lt hp hh
  have hs := (Nat.pow_lt_pow_right (by decide) hh).trans_le R.lanes
  have hi : (toggle h p).testBit h = true := by simp [toggle_diff,lo]
  have own := owner_low lo
  have own' := owner_pair lo
  have neq : p ≠ toggle h p := fun e => by
    have e' := congrArg (fun x => Nat.testBit x h) e
    simp [lo,hi] at e'
  have fa : addr b base stride p ≠ addr b base stride (toggle h p) :=
    fun e => neq (R.addr_inj hp p'fit e)
  intro r hr j hj
  rcases eq_or_ne r p with er|nr
  · subst r
    rw [own,ite_eq_left (Nat.lt_succ_self _)]
    unfold read swapped
    rw [State.write_ne _ _ fa,State.write_eq, lowOut_correct _ _ M R.lanes hs hj]
    by_cases e : j.testBit h
    · have ht := toggle_lt hj hh
      have h0 := old (toggle h p) p'fit (toggle h j) ht
      rw [own',ite_eq_right (Nat.lt_irrefl _)] at h0
      unfold read at h0
      rw [h0]
      simp [stageValue,lo,e,read]
    · have h0 := old p hp j hj
      rw [own,ite_eq_right (Nat.lt_irrefl _)] at h0
      unfold read at h0
      rw [h0]
      simp [stageValue,lo,e,read]
  rcases eq_or_ne r (toggle h p) with er|nr'
  · subst r
    rw [own',ite_eq_left (Nat.lt_succ_self _)]
    unfold read swapped
    rw [State.write_eq,highOut_correct _ _ M R.lanes hs hj]
    by_cases e : j.testBit h
    · have h0 := old (toggle h p) p'fit j hj
      rw [own',ite_eq_right (Nat.lt_irrefl _)] at h0
      unfold read at h0
      rw [h0]
      simp [stageValue,hi,e,read]
    · have h0 := old p hp (toggle h j) (toggle_lt hj hh)
      rw [own,ite_eq_right (Nat.lt_irrefl _)] at h0
      unfold read at h0
      rw [h0]
      simp [stageValue,hi,e,read,toggle_involutive]
  · have n : owner h r ≠ p := fun eq => (owner_eq eq).elim nr nr'
    have oldEq := old r hr j hj
    unfold read at oldEq
    unfold read swapped
    rw [State.write_ne _ _ (fun eq => nr' (R.addr_inj hr p'fit eq)),
      State.write_ne _ _ (fun eq => nr (R.addr_inj hr hp eq)),oldEq]
    have eq : owner h r < p+1 ↔ owner h r < p := by omega
    simp only [eq]


def stage : Cmd := .seq makeMask rows

theorem rowMove_saves (z : Reg) (n₀ : z ≠ 47) (n₁ : z ≠ 48) :
    Rows.saves z (block rowMove) = true := by simp [rowMove,block,Rows.saves,Rows.silent,n₀,n₁]

theorem rowLoop_exec {o : State b} {p k : ℕ} (R : TileRoom b base stride (2^H))
    (hh : h<H) (A : RowArgs s base stride (2^H) h)
    (old : Prefix o s base stride (2^H) h p)
    (idx : s.reg 47=word b p) (rem : s.reg 48=word b k) (dim : p+k=2^H) :
    ∃ t ticks, Exec rowLoop s ticks t ∧ ticks≤1+21*k ∧
      Prefix o t base stride (2^H) h (2^H) ∧ TileFrame s t base stride (2^H) := by
  induction k generalizing s p with
  | zero => exact ⟨s,1,.stop rem,by simp,by simpa using (show p=2^H by omega) ▸ old,fun _ _ => rfl⟩
  | succ k ih =>
    have hp : p < 2^H := by omega
    have pfit : p < 2^b := (hp.trans_le R.lanes).trans Nat.lt_two_pow_self
    have hfit : 2^h < 2^b := ((Nat.pow_lt_pow_right (by decide) hh).trans_le R.lanes).trans
      Nat.lt_two_pow_self
    obtain ⟨u,run,mem⟩ := act_exec A idx pfit hfit
    let v := execute rowMove u
    have actKeep (z : Reg) (hz : z.val<49 ∨ 55<z.val) : u.reg z=s.reg z := by
      have n : z ≠ 49 := fun e => by subst z; contradiction
      exact Rows.saved run z (act_saves z ⟨n,by omega⟩)
    have moveKeep (z : Reg) (hn₀ : z≠47) (hn₁ : z≠48) (hz : z.val<49 ∨ 55<z.val) :
        v.reg z=s.reg z := (Rows.saved (block_exec rowMove u) z (rowMove_saves z hn₀ hn₁)).trans (actKeep z hz)
    have B : RowArgs v base stride (2^H) h :=
      ⟨(moveKeep 40 (by decide) (by decide) (by decide)).trans A.base,
       (moveKeep 41 (by decide) (by decide) (by decide)).trans A.stride,
       (moveKeep 42 (by decide) (by decide) (by decide)).trans A.size,
       ⟨(moveKeep 44 (by decide) (by decide) (by decide)).trans A.signal.dyad,
        (moveKeep 46 (by decide) (by decide) (by decide)).trans A.signal.one,
        (moveKeep 56 (by decide) (by decide) (by decide)).trans A.signal.zero⟩,
       by rw [moveKeep 45 (by decide) (by decide) (by decide)]; exact A.mask⟩
    have cfit : k+1 < 2^b := (show k+1≤b from (by omega : k+1≤2^H).trans R.lanes).trans_lt Nat.lt_two_pow_self
    have idx' : v.reg 47 = word b (p+1) := by
      change Bin.eval .add (u.reg 47) (u.reg 46) = _
      rw [actKeep 47 (by decide),actKeep 46 (by decide),idx,A.signal.one,wAdd]
    have rem' : v.reg 48 = word b k := by
      change Bin.eval .sub (u.reg 48) (u.reg 46) = _
      rw [actKeep 48 (by decide),actKeep 46 (by decide),rem,A.signal.one,wSub cfit (by omega)]
      rfl
    have vm : v.mem = if p.testBit h then s.mem else (swapped s base stride h p).mem := mem
    have next : Prefix o v base stride (2^H) h (p+1) ∧ TileFrame s v base stride (2^H) := by
      cases e : p.testBit h
      · rw [e] at vm
        have F := swap_prefix R hh hp e A.mask old
        exact ⟨fun r hr j hj => by unfold read; rw [vm]; exact F r hr j hj,
          fun a ha => (congrFun vm a).trans (swap_frame R hh hp a ha)⟩
      · rw [e] at vm
        refine ⟨fun r hr j hj => ?_,fun a _ => congrFun vm a⟩
        have nn : owner h r ≠ p := by
          intro he
          have f := owner_zero h r
          rw [he,e] at f
          contradiction
        unfold read
        rw [vm]
        simpa only [ite_true,read,show owner h r < p+1 ↔ owner h r<p by omega] using old r hr j hj
    obtain ⟨t,ticks,ht,charge,final,fr⟩ := ih B next.1 idx' rem' (by omega)
    refine ⟨t,_,.more (rem ▸ wNonzero cfit (by omega)) (.seq run (block_exec _ _)) ht,
      ?_,final,fun a ha => (fr a ha).trans (next.2 a ha)⟩
    have n : (if p.testBit h then 3 else 17) ≤ 17 := by split <;> omega
    simp only [rowMove,List.length_cons,List.length_nil]
    omega

def StageView (s t : State b) (base stride L h : ℕ) : Prop :=
  ∀ r<L, ∀ j<L, read t base stride r j = stageValue s base stride h r j

theorem rows_exec (R : TileRoom b base stride (2^H)) (hh : h<H)
    (A : RowArgs s base stride (2^H) h) :
    ∃ t ticks, Exec rows s ticks t ∧ ticks≤3+21*(2^H) ∧
      StageView s t base stride (2^H) h ∧ TileFrame s t base stride (2^H) := by
  let u := execute rowBegin s
  have A' : RowArgs u base stride (2^H) h :=
    ⟨A.base,A.stride,A.size,⟨A.signal.dyad,A.signal.one,A.signal.zero⟩,A.mask⟩
  have h : Prefix s u base stride (2^H) h 0 := by
    intro r hr j hj
    simp only [Nat.not_lt_zero,ite_false]
    rfl
  obtain ⟨t,k,run,charge,view,fr⟩ := rowLoop_exec R hh A' h rfl A.size (by omega)
  refine ⟨t,2+k,.seq (block_exec _ _) run,by omega,?_,fr⟩
  intro r hr j hj
  rw [view r hr j hj,ite_eq_left (owner_lt hr hh)]

theorem stage_exec (R : TileRoom b base stride (2^H)) (hh : h<H)
    (baseReg : s.reg 40=word b base) (strideReg : s.reg 41=word b stride)
    (sizeReg : s.reg 42=word b (2^H)) (A : Signals s h) :
    ∃ t ticks, Exec stage s ticks t ∧ ticks≤7+29*(2^H) ∧
      StageView s t base stride (2^H) h ∧ TileFrame s t base stride (2^H) := by
  have fs := (Nat.pow_lt_pow_right (by decide) hh).trans_le R.lanes
  obtain ⟨u,run,M,mem⟩ := makeMask_exec A sizeReg R.lanes fs
  have keep (z : Reg) (ne : z ≠ 45 ∧ z ≠ 47 ∧ z ≠ 48 ∧ z ≠ 49) :
      u.reg z = s.reg z := Rows.saved run z (mask_saves z ne)
  have A' : RowArgs u base stride (2^H) h :=
    ⟨(keep 40 (by decide)).trans baseReg,(keep 41 (by decide)).trans strideReg,
     (keep 42 (by decide)).trans sizeReg,
     ⟨(keep 44 (by decide)).trans A.dyad,(keep 46 (by decide)).trans A.one,
      (keep 56 (by decide)).trans A.zero⟩,M⟩
  obtain ⟨t,k,rt,cost,view,fr⟩ := rows_exec R hh A'
  refine ⟨t,_,.seq run rt,by omega,?_,fun a ha => (fr a ha).trans (congrFun mem a)⟩
  intro r hr j hj
  rw [view r hr j hj]
  simp [stageValue,read,mem]

theorem stage_saves (z : Reg) (h : z.val<45 ∨ z=46 ∨ 55<z.val) :
    Rows.saves z stage = true := by
  have n (d : Reg) (hd : d.val=45 ∨ (47≤d.val ∧ d.val≤55)) : z≠d := by
    intro e; subst z
    rcases h with a|a|a
    · omega
    · subst d; rcases hd with hd|hd <;> contradiction
    · omega
  have sc : Rows.saves z act = true := act_saves z ⟨n _ (by decide),by
    rcases h with h|h|h
    · omega
    · subst z; decide
    · omega⟩
  simp [stage,mask_saves z ⟨n _ (by decide),n _ (by decide),n _ (by decide),n _ (by decide)⟩,
    rows,rowBegin,rowLoop,rowBody,rowMove_saves _ (n _ (by decide)) (n _ (by decide)),block,
    Rows.saves,Rows.silent,sc,n 47 (by decide),n 48 (by decide)]

end WMI.StepTranspose
