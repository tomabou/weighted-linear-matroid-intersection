import WMI.TensorIndexPairs
import WMI.PackedPeek
import WMI.CostProfileResident

/-! Reuse one compact packet/lane tape for every row of the small
selected-column block, with no repeated integer division. -/
namespace WMI.TensorPrune.GatherRow
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge WMI.Cost.ProfileDriver
variable {b : ℕ} {s : State b}

def pre (q : ℕ) : List Op :=
  [.mov 230 200,.load 231 202,.lit 232 q,.alu .add 205 202 219,.load 233 205]
def post : List Op :=
  [.store 201 234,.alu .add 201 201 219,.alu .add 202 205 219,.alu .sub 203 203 219]
def step (q : ℕ) : Cmd := .seq (block (pre q)) (.seq (Peek.code q) (block post))
def loop (q : ℕ) : Cmd := .loop 203 (step q)

structure Args (s : State b) (row dst pairs n : ℕ) : Prop where
  row : s.reg 200=word b row
  dst : s.reg 201=word b dst
  pairs : s.reg 202=word b pairs
  count : s.reg 203=word b n
  one : s.reg 219=word b 1

structure Room (b row rowlen dst pairs n : ℕ) : Prop where
  rowFit : row+rowlen≤2^b
  dstFit : dst+n<2^b
  pairsFit : pairs+2*n<2^b
  rowApart : Apart row rowlen dst n
  pairsApart : Apart pairs (2*n) dst n

theorem one {F : Type} {q row dst pairs n packet : ℕ} {lane : Fin b}
    (e : F ≃ Fin q) (A : Args s row dst pairs (n+1))
    (hP : s.mem (word b pairs)=word b packet)
    (hL : s.mem (word b (pairs+1))=word b lane.val)
    {x : F} (hM : Enc (Image.codec e) s (word b (row+packet*q)) lane x)
    (hR : row+packet*q+q≤2^b) (hn : n+1<2^b) (hd : dst<2^b) :
    ∃ t, Exec (step q) s (13+7*q) t ∧ Args t row (dst+1) (pairs+2) n ∧
      t.mem (word b dst)=word b (e x).val ∧ Frame s t dst 1 := by
  let u := execute (pre q) s
  have h205 : u.reg 205=word b (pairs+1) := by
    change Bin.eval .add (s.reg 202) (s.reg 219) = _
    rw [A.pairs,A.one,wAdd]
  have hU : Peek.Input u row packet q lane := by
    refine ⟨A.row,?_,rfl,?_⟩
    · change s.mem (s.reg 202)=_
      rw [A.pairs,hP]
    · change s.mem (u.reg 205)=_
      rw [h205,hL]
  have hu : u.mem=s.mem := rfl
  have hMU : Enc (Image.codec e) u (word b (row+packet*q)) lane x := by
    intro j
    unfold hit
    rw [hu]
    exact hM j
  obtain ⟨v,he,hv,hvm,_⟩ := Peek.peek_exec e hU hMU hR
  have saves (z : Reg) (h : z.val<234) : v.reg z=u.reg z :=
    Rows.saved he z (Peek.saves q z (.inl h))
  have h200 : v.reg 200=word b row := (saves _ (by decide)).trans A.row
  have h201 : v.reg 201=word b dst := (saves _ (by decide)).trans A.dst
  have h203 : v.reg 203=word b (n+1) := (saves _ (by decide)).trans A.count
  have h205' : v.reg 205=word b (pairs+1) := (saves _ (by decide)).trans h205
  have h219 : v.reg 219=word b 1 := (saves _ (by decide)).trans A.one
  let t := execute post v
  have tf : t.mem=(v.write (word b dst) (word b (e x).val)).mem := by
    change (v.write (v.reg 201) (v.reg 234)).mem = _
    rw [h201,hv]
  refine ⟨t,?_,⟨h200,?_,?_,?_,h219⟩,?_,?_⟩
  · have out : Exec (step q) s ((pre q).length+((4+7*q)+post.length)) t :=
      .seq (block_exec _ _) (.seq he (block_exec _ _))
    convert out using 1
    simp [pre,post]; omega
  · change Bin.eval .add (v.reg 201) (v.reg 219) = _
    rw [h201,h219,wAdd]
  · change Bin.eval .add (v.reg 205) (v.reg 219) = _
    rw [h205',h219,wAdd]
  · change Bin.eval .sub (v.reg 203) (v.reg 219) = _
    rw [h203,h219,wSub hn (by omega : 1≤n+1)]
    rfl
  · rw [tf,State.write_eq]
  · intro a ha
    have h : a≠word b dst := by
      intro e'
      rw [e',word_exact hd] at ha
      omega
    rw [tf,State.write_ne _ _ h,hvm,hu]

def RowImage {F : Type} {q : ℕ} (e : F ≃ Fin q) (s : State b)
    (row packets L : ℕ) {n : ℕ} (X : Fin n → F) : Prop :=
  ∀ j : Fin n, j.val/L < packets →
    ∀ lane : Fin b, lane.val=j.val%L →
      Enc (Image.codec e) s (word b (row+(j.val/L)*q)) lane (X j)

theorem RowImage.frame {F : Type} {q : ℕ} {e : F ≃ Fin q}
    {u : State b} {row packets L n dst d : ℕ} {X : Fin n → F}
    (H : RowImage e s row packets L X) (hf : Frame s u dst d)
    (fit : row+packets*q≤2^b) (apart : Apart row (packets*q) dst d) :
    RowImage e u row packets L X := by
  intro j hj lane hL z
  have hz := (e z).isLt
  have h := Nat.mul_le_mul_right q (show j.val/L+1≤packets by omega)
  rw [Nat.succ_mul] at h
  have at' : slot (Image.codec e) (word b (row+(j.val/L)*q)) z =
      word b (row+(j.val/L)*q+(e z).val) := wAdd _ _
  unfold hit
  rw [at',hf _ (by rw [word_exact (by omega)]; unfold Apart at apart; omega),←at']
  exact H j hj lane hL z

private theorem pairs_length {n L : ℕ} (xs : List (Fin n)) :
    ((xs.map Fin.val).flatMap (fun x => [x/L,x%L])).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih]
    change 2+2*js.length = 2*(js.length+1)
    omega

theorem iterate {F : Type} {q row dst pairs packets L n : ℕ} (e : F ≃ Fin q)
    (X : Fin n → F) (js : List (Fin n))
    (A : Args s row dst pairs js.length) (H : RowImage e s row packets L X)
    (P : IndexPairs.Pairs s pairs L (js.map Fin.val))
    (R : Room b row (packets*q) dst pairs js.length)
    (hL : 0<L) (hwidth : L≤b) (hcover : n≤packets*L) :
    ∃ t, Exec (loop q) s ((15+7*q)*js.length+1) t ∧
      Tape t dst (js.map fun j => (e (X j)).val) ∧ Frame s t dst js.length := by
  induction js generalizing s dst pairs with
  | nil => exact ⟨s,.stop A.count,trivial,fun _ _ => rfl⟩
  | cons j js ih =>
    let lane : Fin b := ⟨j.val%L,(Nat.mod_lt _ hL).trans_le hwidth⟩
    have hp : j.val/L < packets :=
      (Nat.div_lt_iff_lt_mul hL).mpr (j.isLt.trans_le hcover)
    have hF := Nat.mul_le_mul_right q (show j.val/L+1≤packets by omega)
    rw [Nat.succ_mul] at hF
    have rfit := R.rowFit
    have dfit : dst+(js.length+1)<2^b := R.dstFit
    have pfit : pairs+2*(js.length+1)<2^b := R.pairsFit
    have da : Apart row (packets*q) dst (js.length+1) := R.rowApart
    have pa : Apart pairs (2*(js.length+1)) dst (js.length+1) := R.pairsApart
    unfold Apart at da pa
    change s.mem (word b pairs)=word b (j.val/L) ∧
      s.mem (word b (pairs+1))=word b lane.val ∧
      IndexPairs.Pairs s (pairs+1+1) L (js.map Fin.val) at P
    obtain ⟨u,he,hA,hx,hf⟩ := one e A P.1 P.2.1 (H j hp lane rfl)
      (by omega) (by omega) (by omega)
    have len := pairs_length (L:=L) js
    have hU := H.frame hf rfit (by unfold Apart; omega)
    have pU : IndexPairs.Pairs u (pairs+2) L (js.map Fin.val) := by
      apply P.2.2.frame hf <;> rw [len]
      · omega
      · unfold Apart; omega
    have rU : Room b row (packets*q) (dst+1) (pairs+2) js.length :=
      ⟨rfit,by omega,by omega,by unfold Apart; omega,by unfold Apart; omega⟩
    obtain ⟨t,ht,hT,hft⟩ := ih hA hU pU rU
    have go : s.reg 203 ≠ word b 0 := by
      rw [A.count]
      apply wNonzero
      · simp; omega
      · simp
    refine ⟨t,?_,?_,?_⟩
    · have E : Exec (loop q) s (1+(13+7*q)+1+((15+7*q)*js.length+1)) t :=
        .more go he ht
      rw [List.length_cons,Nat.mul_succ]
      rwa [show 1+(13+7*q)+1+((15+7*q)*js.length+1) =
        (15+7*q)*js.length+(15+7*q)+1 by omega] at E
    · refine ⟨?_,hT⟩
      rw [hft _ (.inl (by rw [word_exact (by omega)]; omega)),hx]
    · intro a ha
      simp only [List.length_cons] at ha
      exact (hft _ (by omega)).trans (hf _ (by omega))

theorem resident_row {F : Type} [Field F] {q rows src : ℕ} {g : Layout}
    (e : F ≃ Fin q) {M : Matrix (Fin rows) (Fin g.columns) F}
    (H : PackedMat e s g src M) (i : Fin rows) (hL : 0<g.lanes) :
    RowImage e s (src+i.val*rowWords g q) g.packets g.lanes (M i) := by
  intro j hP lane hj
  have hv : j.val/g.lanes*g.lanes+lane.val=j.val := by
    rw [hj]
    have := Nat.mod_add_div j.val g.lanes
    rwa [Nat.mul_comm,Nat.add_comm] at this
  have hf : j.val/g.lanes*g.lanes+lane.val<g.columns := by rw [hv]; exact j.isLt
  have hi : (⟨j.val/g.lanes*g.lanes+lane.val,hf⟩ : Fin g.columns)=j := Fin.ext hv
  have hh := H i (j.val/g.lanes) hP lane (by rw [hj]; exact Nat.mod_lt _ hL) hf
  rwa [hi] at hh

theorem keeps (q : ℕ) {z : Reg}
    (hz : z.val<200 ∨ (205<z.val ∧ z.val<230) ∨ 238<z.val) :
    Rows.saves z (loop q) = true := by
  have hn (w : Reg) (hw : 200≤w.val ∧ w.val≤205) : z ≠ w := by
    intro e
    rw [e] at hz
    omega
  have hm (w : Reg) (hw : 230≤w.val ∧ w.val≤233) : z ≠ w := by
    intro e
    rw [e] at hz
    omega
  have hp := Peek.saves q z (by omega)
  simp [loop,step,pre,post,block,Rows.saves,Rows.silent,
    hn 201 (by decide),hn 202 (by decide),hn 203 (by decide),hn 205 (by decide),
    hm 230 (by decide),hm 231 (by decide),hm 232 (by decide),hm 233 (by decide),hp]

end WMI.TensorPrune.GatherRow
