import WMI.StepPriorityRows

/-! Install a new frozen physical column order: transpose, gather whole
packed rows in the requested chronological order, transpose back.
Actual sorted/index tapes are inputs to this Step-local data movement. -/
namespace WMI.StepTranspose.PriorityColumns
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache

variable {F : Type} {b q H z y p d a c w rp cp : ℕ} {s t : State b}
  {e : F ≃ Fin q}

structure Args (s : State b) (p d a c w rp cp q H z y : ℕ) : Prop where
  src : s.reg 64=word b p
  dst : s.reg 65=word b d
  transpose : s.reg 66=word b a
  gather : s.reg 67=word b c
  work : s.reg 68=word b w
  planes : s.reg 69=word b q
  depth : s.reg 70=word b H
  lanes : s.reg 71=word b (2^H)
  rows : s.reg 72=word b z
  cols : s.reg 73=word b y
  rowIDs : s.reg 74=word b rp
  colIDs : s.reg 75=word b cp

structure Room (b p d a c w rp cp q H z y : ℕ) (ρ : Fin y → Fin y) : Prop where
  first : Planes.Room b q p a w H z y
  middle : IndexCopy.RectRoom b q a rp cp (Rows.stride z q (2^H)) q c y
    (Rows.parts z (2^H)) (PriorityRows.ids ρ) id
  last : Planes.Room b q c d w H y z
  rowTape : rp+y≤a ∧ rp+y≤w
  colTape : cp+Rows.parts z (2^H)≤a ∧ cp+Rows.parts z (2^H)≤w

def before : List Op :=
  [.mov 6 64,.mov 7 66,.mov 8 72,.mov 9 73,.mov 12 68,.mov 13 69,.mov 16 71,.mov 17 70]

def middle : List Op :=
  [.lit 186 1,.mov 185 69,.mov 199 66,.mov 206 67,.mov 200 74,.mov 201 75,.mov 202 73,
    .alu .add 203 72 71,.alu .sub 203 203 186,.alu .shr 203 203 70,
    .alu .mul 204 203 69,.mov 205 69]

def after : List Op :=
  [.mov 6 67,.mov 7 65,.mov 8 73,.mov 9 72,.mov 12 68,.mov 13 69,.mov 16 71,.mov 17 70]

def command (q : ℕ) : Cmd := .seq (block before) (.seq (Planes.code q) (.seq (block middle)
  (.seq PriorityRows.command (.seq (block after) (Planes.code q)))))

private theorem transpose_saves (q : ℕ) (r : Reg) (hr : 64≤r.val ∧ r.val≤75) :
    Rows.saves r (Planes.code q)=true := by
  have hs := Stripe.saves r ⟨Or.inr ⟨by omega,by omega⟩,by intro h;subst r;omega⟩
  have ne (i : Reg) (h : (i.val < 64) ∨ (185 ≤ i.val)) : r≠i := by intro eq; subst i;omega
  have pp (k : Fin q) : Rows.saves r (Planes.plane k.val)=true := by
    simp [Planes.plane,Planes.before,Rect.cold,Rect.ceilSetup,Rect.code,Rect.setup,Grid.command,
      Grid.beginStripe,Grid.advanceStripe,block,Rows.saves,Rows.silent,hs,
      ne 10 (by decide),ne 11 (by decide),ne 14 (by decide),ne 15 (by decide),ne 18 (by decide),
      ne 19 (by decide),ne 20 (by decide),ne 21 (by decide),ne 22 (by decide),ne 23 (by decide),
      ne 24 (by decide),ne 32 (by decide),ne 33 (by decide),ne 34 (by decide),ne 35 (by decide),
      ne 36 (by decide),ne 37 (by decide),ne 38 (by decide),ne 59 (by decide),ne 60 (by decide),
      ne 61 (by decide),ne 62 (by decide)]
  unfold Planes.code
  generalize List.finRange q = ls
  induction ls with
  | nil => rfl
  | cons k ks ih => simp [Planes.each,Rows.saves,pp,ih]

theorem transpose_middle_saves (q : ℕ) (r : Reg) (hr : 64≤r.val ∧ r.val<180) :
    Rows.saves r (Planes.code q)=true := by
  have hs := Stripe.saves r ⟨Or.inr ⟨by omega,by omega⟩,by intro h;subst r;omega⟩
  have ne (i : Reg) (h : (i.val < 64) ∨ (180 ≤ i.val)) : r≠i := by intro eq; subst i;omega
  have pp (k : Fin q) : Rows.saves r (Planes.plane k.val)=true := by
    simp [Planes.plane,Planes.before,Rect.cold,Rect.ceilSetup,Rect.code,Rect.setup,Grid.command,
      Grid.beginStripe,Grid.advanceStripe,block,Rows.saves,Rows.silent,hs,
      ne 10 (by decide),ne 11 (by decide),ne 14 (by decide),ne 15 (by decide),ne 18 (by decide),
      ne 19 (by decide),ne 20 (by decide),ne 21 (by decide),ne 22 (by decide),ne 23 (by decide),
      ne 24 (by decide),ne 32 (by decide),ne 33 (by decide),ne 34 (by decide),ne 35 (by decide),
      ne 36 (by decide),ne 37 (by decide),ne 38 (by decide),ne 59 (by decide),ne 60 (by decide),
      ne 61 (by decide),ne 62 (by decide)]
  unfold Planes.code
  generalize List.finRange q = ls
  induction ls with
  | nil => rfl
  | cons k ks ih => simp [Planes.each,Rows.saves,pp,ih]

theorem abi_saves (q : ℕ) (r : Reg) (hr : 64≤r.val ∧ r.val≤75) :
    Rows.saves r (command q)=true := by
  have low (j : Reg) (hj : j.val<64) : r≠j := by intro eq;subst j;omega
  have high (j : Reg) (hj : 185≤j.val) : r≠j := by intro eq;subst j;omega
  have frames := transpose_saves q r hr
  have rows := IndexCopy.rect_saves r (Or.inl (by omega))
  simp [command,PriorityRows.command,before,middle,after,block,Rows.saves,Rows.silent,
    frames,rows,low 6 (by decide),low 7 (by decide),low 8 (by decide),low 9 (by decide),
    low 12 (by decide),low 13 (by decide),low 16 (by decide),low 17 (by decide),
    high 185 (by decide),high 186 (by decide),high 199 (by decide),high 200 (by decide),
    high 201 (by decide),high 202 (by decide),high 203 (by decide),high 204 (by decide),
    high 205 (by decide),high 206 (by decide)]

theorem main_saves (q : ℕ) (r : Reg) (hr : 64≤r.val ∧ r.val<180) :
    Rows.saves r (command q)=true := by
  have low (j : Reg) (hj : j.val<64) : r≠j := by intro eq;subst j;omega
  have high (j : Reg) (hj : 185≤j.val) : r≠j := by intro eq;subst j;omega
  have frames := transpose_middle_saves q r hr
  have rows := IndexCopy.rect_saves r (Or.inl (by omega))
  simp [command,PriorityRows.command,before,middle,after,block,Rows.saves,Rows.silent,
    frames,rows,low 6 (by decide),low 7 (by decide),low 8 (by decide),low 9 (by decide),
    low 12 (by decide),low 13 (by decide),low 16 (by decide),low 17 (by decide),
    high 185 (by decide),high 186 (by decide),high 199 (by decide),high 200 (by decide),
    high 201 (by decide),high 202 (by decide),high 203 (by decide),high 204 (by decide),
    high 205 (by decide),high 206 (by decide)]

private theorem setup_middle (A : Args s p d a c w rp cp q H z y)
    (R : Planes.Room b q p a w H z y) :
    IndexCopy.RectArgs (execute middle s) q a rp cp (Rows.stride z q (2^H)) q c y
      (Rows.parts z (2^H)) := by
  let u := execute middle s
  have hB : H<b := Nat.lt_two_pow_self.trans_le R.lanes
  have hZ := R.xyz
  have hh := hB.trans (Nat.lt_two_pow_self (n:=b))
  have fx : z+2^H-1<2^b := by omega
  have unit : 1≤z+2^H := (Nat.two_pow_pos H).trans_le (Nat.le_add_left _ _)
  have count : u.reg 203=word b (Rows.parts z (2^H)) := by
    change Bin.eval .shr (Bin.eval .sub (Bin.eval .add (s.reg 72) (s.reg 71)) (word b 1)) (s.reg 70) = _
    rw [A.rows,A.lanes,A.depth,wAdd,wSub hZ unit]
    change (if (word b H).val < b then word b ((word b (z+2^H-1)).val >>> (word b H).val) else word b 0) = _
    rw [word_exact hh,word_exact fx,ite_eq_left hB,Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨A.planes,rfl,A.transpose,A.rowIDs,A.colIDs,A.cols,count,?_,A.planes,A.gather⟩
  change Bin.eval .mul (u.reg 203) (s.reg 69) = _
  rw [count,A.planes,wMul]
  rfl

private theorem arguments (A : Args s p d a c w rp cp q H z y)
    (keep : ∀ r : Reg, (64≤r.val ∧ r.val≤75) → t.reg r=s.reg r) :
    Args t p d a c w rp cp q H z y := by
  constructor
  all_goals rw [keep _ (by decide)]
  all_goals first | exact A.src | exact A.dst | exact A.transpose | exact A.gather | exact A.work | exact A.planes | exact A.depth | exact A.lanes | exact A.rows | exact A.cols | exact A.rowIDs | exact A.colIDs

def cost (q H z y : ℕ) :=
  28+q*Planes.costPlane z y H+PriorityRows.ticks q H y z+q*Planes.costPlane y z H

theorem exec (e : F ≃ Fin q) (ρ : Fin y → Fin y) (X : Fin z → Fin y → F)
    (A : Args s p d a c w rp cp q H z y) (R : Room b p d a c w rp cp q H z y ρ)
    (RI : IndexCopy.Index s rp y (PriorityRows.ids ρ))
    (CI : IndexCopy.Index s cp (Rows.parts z (2^H)) id)
    (I : Planes.FieldImage e s p H z y R.first.lanes X) :
    ∃ t n, Exec (command q) s n t ∧ n≤cost q H z y ∧
      Planes.FieldImage e t d H z y R.last.lanes (fun i j => X i (ρ j)) ∧
      (∀ x : Word b,(x.val < w ∨ w+2^H≤x.val) →
        (x.val < a ∨ Planes.endDst a q H z y≤x.val) →
        (x.val < c ∨ c+y*(Rows.parts z (2^H)*q)≤x.val) →
        (x.val < d ∨ Planes.endDst d q H y z≤x.val) → t.mem x=s.mem x) := by
  let u := execute before s
  have A₁ : Planes.Args u p a w q H z y :=
    ⟨A.src,A.transpose,A.rows,A.cols,A.work,A.planes,A.lanes,A.depth⟩
  obtain ⟨v,n,tr,htr,fr,VI⟩ := Planes.field_exec e A₁ R.first X I
  have now : Args v p d a c w rp cp q H z y := arguments A
    (fun r h => (Rows.saved tr r (transpose_saves q r h)).trans
      (Rows.saved (block_exec before s) r (by
        have ne (j : Reg) (hj : j.val < 64) : r≠j := by intro eq;subst r;omega
        simp [before,block,Rows.saves,Rows.silent,ne 6 (by decide),ne 7 (by decide),ne 8 (by decide),
          ne 9 (by decide),ne 12 (by decide),ne 13 (by decide),ne 16 (by decide),ne 17 (by decide)])))
  let m := execute middle v
  have rp' : IndexCopy.Index m rp y (PriorityRows.ids ρ) := by
    intro i hi
    change v.mem (word b (rp+i)) = _
    have hb := R.first.fitDst
    have aa := R.rowTape
    have h₁ : rp+i<2^b := by unfold Planes.endDst Rect.endOf at hb;omega
    rw [fr _ (Or.inl (by rw [word_exact h₁];omega)) (Or.inl (by rw [word_exact h₁];omega))]
    exact RI i hi
  have cp' : IndexCopy.Index m cp (Rows.parts z (2^H)) id := by
    intro j hj
    change v.mem (word b (cp+j)) = _
    have hb := R.first.fitDst
    have aa := R.colTape
    have h₁ : cp+j<2^b := by unfold Planes.endDst Rect.endOf at hb;omega
    rw [fr _ (Or.inl (by rw [word_exact h₁];omega)) (Or.inl (by rw [word_exact h₁];omega))]
    exact CI j hj
  obtain ⟨g,row,fg,GI⟩ := PriorityRows.exec e ρ R.first.lanes (fun j i => X i j)
    (setup_middle now R.first) R.middle rp' cp' VI
  have now' : Args g p d a c w rp cp q H z y := arguments now (fun r hr =>
    (Rows.saved row r (IndexCopy.rect_saves r (Or.inl (by omega)))).trans
      (Rows.saved (block_exec middle v) r (by
        have ne (j : Reg) (hj : 185≤j.val) : r≠j := by intro eq;subst r;omega
        simp [middle,block,Rows.saves,Rows.silent,ne 185 (by decide),ne 186 (by decide),ne 199 (by decide),
          ne 200 (by decide),ne 201 (by decide),ne 202 (by decide),ne 203 (by decide),ne 204 (by decide),
          ne 205 (by decide),ne 206 (by decide)])))
  let k := execute after g
  have A₂ : Planes.Args k c d w q H y z :=
    ⟨now'.gather,now'.dst,now'.cols,now'.rows,now'.work,now'.planes,now'.lanes,now'.depth⟩
  have GI' : Planes.FieldImage e k c H y z R.last.lanes (fun j i => X i (ρ j)) := GI
  obtain ⟨t,l,tr',htr',fr',TI⟩ := Planes.field_exec e A₂ R.last (fun j i => X i (ρ j)) GI'
  refine ⟨t,_,.seq (block_exec _ _) (.seq tr (.seq (block_exec _ _) (.seq row (.seq (block_exec _ _) tr')))),
    ?_,TI,fun x hw ha hc hd => (fr' x hd hw).trans ((fg x hc).trans (fr x ha hw))⟩
  simp only [cost,before,middle,after,List.length_cons,List.length_nil]
  omega

theorem compiled (e : F ≃ Fin q) (ρ : Fin y → Fin y) (X : Fin z → Fin y → F)
    (A : Args s p d a c w rp cp q H z y) (R : Room b p d a c w rp cp q H z y ρ)
    (RI : IndexCopy.Index s rp y (PriorityRows.ids ρ))
    (CI : IndexCopy.Index s cp (Rows.parts z (2^H)) id)
    (I : Planes.FieldImage e s p H z y R.first.lanes X)
    (pc : (command q).span < 2^b) :
    ∃ t n, RAM.run (compile (command q)) (n+1) (word b 0) s=some t ∧
      n+1≤cost q H z y+1 ∧ Planes.FieldImage e t d H z y R.last.lanes (fun i j => X i (ρ j)) ∧
      (∀ x : Word b,(x.val<w ∨ w+2^H≤x.val) →
        (x.val<a ∨ Planes.endDst a q H z y≤x.val) →
        (x.val<c ∨ c+y*(Rows.parts z (2^H)*q)≤x.val) →
        (x.val<d ∨ Planes.endDst d q H y z≤x.val) → t.mem x=s.mem x) := by
  obtain ⟨t,n,run,b,numerical,frame⟩ := exec e ρ X A R RI CI I
  exact ⟨t,n,run.run_compile pc,by omega,numerical,frame⟩

end WMI.StepTranspose.PriorityColumns
