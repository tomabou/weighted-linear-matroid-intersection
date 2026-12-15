import WMI.StepColumnMapInstall
import WMI.StepColumnBank

/-! # Full one-side physical re-encoding at a frozen Step boundary

The only schedule input is the true new forward tape. One native call
composes the old inverse, installs the new inverse, generates its packet
identity list from the live row count, copies actual packed symbols, and
returns the newly ordered suspended bank. -/
namespace WMI.StepTranspose.ColumnRecode
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache
variable {F : Type} [Field F] {b q H r n G N m p u d a c w cp : ℕ}
  {s t : State b} {e : F ≃ Fin q} {C : Cache F r n} {hb : 2^H≤b}
  {old new : Fin n ≃ Fin n}

def packetBoot : List Op :=
  [.mov 198 75,.lit 197 1,.alu .add 199 72 71,.alu .sub 199 199 197,.alu .shr 199 199 70]
def packetCode : Cmd := .seq (block packetBoot) IndexCopy.iota
def code (q : ℕ) : Cmd :=
  .seq ColumnRelative.installCode (.seq packetCode (ColumnCommit.code q))
def debit (q H r n : ℕ) :=
  ColumnRelative.installTicks n+(8+6*Rows.parts r (2^H))+ColumnCommit.fee q H r n

structure Args (s : State b) (m p u d a c w cp q H r n G N : ℕ) : Prop where
  map : ColumnRelative.Args s m p u n
  reorder : PriorityColumns.Args s (ColumnBank.slab G N q r n) d a c w u cp q H r n

structure Room (b m p u d a c w cp q H r n G N : ℕ) (old new : Fin n ≃ Fin n) : Prop where
  map : ColumnRelative.Room b m p u n
  forward : Position.Room b p m n
  commit : ColumnCommit.Room b (ColumnBank.slab G N q r n) d a c w u cp q H r n
    (ColumnRelative.perm old new)
  oldLow : m+n≤Bank.ptr G N
  tapes : Bank.top (Bank.raw G N) q r n (2^H)≤u
  packet : u+n≤cp
  lease : cp+Rows.parts r (2^H)≤a ∧ cp+Rows.parts r (2^H)≤c ∧
    cp+Rows.parts r (2^H)≤d ∧ cp+Rows.parts r (2^H)≤w

def Frame (s t : State b) (m _p u d a c w cp q H r n G N : ℕ) : Prop :=
  ∀ x : Word b, (x.val<m ∨ m+n≤x.val) → (x.val<u ∨ u+n≤x.val) →
    (x.val<cp ∨ cp+Rows.parts r (2^H)≤x.val) →
    (x.val<ColumnBank.slab G N q r n ∨
      ColumnBank.slab G N q r n+ColumnCommit.words q H r n≤x.val) →
    (x.val<w ∨ w+2^H≤x.val) →
    (x.val<a ∨ Planes.endDst a q H r n≤x.val) →
    (x.val<c ∨ c+n*(Rows.parts r (2^H)*q)≤x.val) →
    (x.val<d ∨ Planes.endDst d q H n r≤x.val) → t.mem x=s.mem x

theorem map_saves (j : Reg) (h : 64≤j.val ∧ j.val≤75) :
    Rows.saves j ColumnRelative.installCode=true := by
  have ne (x : Reg) (hx : 185≤x.val) : j≠x := by intro eq;subst x;omega
  have ni (x : Reg) (hx : 93≤x.val) : j≠x := by intro eq;subst x;omega
  simp [ColumnRelative.installCode,ColumnRelative.code,ColumnRelative.installBoot,ColumnRelative.setup,
    block,Rows.saves,Rows.silent,IndexCopy.saves j (.inl (by omega)) (ne 206 (by decide))
      (ne 208 (by decide)) (ne 209 (by decide)) (ne 210 (by decide)),
    ne 185 (by decide),ne 186 (by decide),ne 205 (by decide),ne 206 (by decide),ne 207 (by decide),
    ne 208 (by decide),ne 209 (by decide), ni 95 (by decide),ni 97 (by decide),ni 99 (by decide),
    Position.init_saves j (Or.inl (by omega))]

theorem packet_saves (j : Reg) (h : j.val<197) : Rows.saves j packetCode=true := by
  have ne (x : Reg) (hx : 197≤x.val) : j≠x := by intro eq;subst x;omega
  simp [packetCode,packetBoot,IndexCopy.iota,IndexCopy.iotaStart,IndexCopy.iotaStep,
    block,Rows.saves,Rows.silent,ne 197 (by decide),ne 198 (by decide),ne 199 (by decide),
    ne 200 (by decide),ne 201 (by decide)]

theorem packet_exec
    (A : PriorityColumns.Args s (ColumnBank.slab G N q r n) d a c w u cp q H r n)
    (hb : 2^H≤b) (h : r+2^H<2^b) (hp : cp+Rows.parts r (2^H)≤2^b) :
    ∃ t, Exec packetCode s (8+6*Rows.parts r (2^H)) t ∧
      IndexCopy.Index t cp (Rows.parts r (2^H)) id ∧
      Gather.Outside s t cp (Rows.parts r (2^H)) := by
  let z := execute packetBoot s
  have H' : H<b := Nat.lt_two_pow_self.trans_le hb
  have hz := Nat.two_pow_pos H
  have hw : r+2^H-1<2^b := by omega
  have hr : r<2^b := by omega
  have Cout : z.reg 199=word b (Rows.parts r (2^H)) := by
    change Bin.eval .shr (Bin.eval .sub (Bin.eval .add (s.reg 72) (s.reg 71)) (word b 1)) (s.reg 70)=_
    rw [A.rows,A.lanes,A.depth,wAdd,wSub h ((Nat.two_pow_pos H).trans_le (Nat.le_add_left _ _))]
    change (if (word b H).val<b then word b ((word b (r+2^H-1)).val >>> (word b H).val)
      else word b 0)=_
    rw [word_exact (H'.trans Nat.lt_two_pow_self),word_exact hw,ite_eq_left H',
      Nat.shiftRight_eq_div_pow]
    rfl
  obtain ⟨t,run,I,fr⟩ := IndexCopy.iota_exec (s:=z) A.colIDs Cout
    ((Rows.parts_le (Nat.two_pow_pos H)).trans_lt hr) hp
  refine ⟨t,?_,I,fun x hx => fr x hx⟩
  rw [show 8+6*Rows.parts r (2^H)=packetBoot.length+(3+6*Rows.parts r (2^H)) by
    simp [packetBoot];omega]
  exact .seq (block_exec _ _) run

private theorem args_keep
    (A : PriorityColumns.Args s (ColumnBank.slab G N q r n) d a c w u cp q H r n)
    (fr : ∀ x : Reg, 64≤x.val ∧ x.val≤75 → t.reg x=s.reg x) :
    PriorityColumns.Args t (ColumnBank.slab G N q r n) d a c w u cp q H r n := by
  constructor
  all_goals rw [fr _ (by decide)]
  all_goals first | exact A.src | exact A.dst | exact A.transpose | exact A.gather | exact A.work | exact A.planes | exact A.depth | exact A.lanes | exact A.rows | exact A.cols | exact A.rowIDs | exact A.colIDs

theorem exec (A : Args s m p u d a c w cp q H r n G N)
    (R : Room b m p u d a c w cp q H r n G N old new)
    (O : Position.Image s m old) (N' : Position.Forward s p new)
    (S : Bank.Suspended e (CrossBlock.permute old C) s (Nat.two_pow_pos H) hb G N)
    (empty : C.history.length=0) :
    ∃ t k, Exec (code q) s k t ∧ k≤debit q H r n ∧ Position.Image t m new ∧
      Bank.Suspended e (CrossBlock.permute new C) t (Nat.two_pow_pos H) hb G N ∧
      Frame s t m p u d a c w cp q H r n G N := by
  obtain ⟨v,e₁,iv,_,rel,fr₁⟩ := ColumnRelative.install A.map R.map R.forward O N'
  have A₁ := args_keep A.reorder (fun j hj => Rows.saved e₁ j (map_saves j hj))
  have hP := R.lease.2.2.2.trans (show w≤2^b from
    (Nat.le_add_right _ _).trans R.commit.reorder.first.fitWork)
  obtain ⟨x,e₂,ci,fr₂⟩ := packet_exec A₁ hb R.commit.reorder.first.xyz hP
  have A₂ := args_keep A₁ (fun j hj => Rows.saved e₂ j (packet_saves j (by omega)))
  have ri (j : ℕ) (hj : j<n) : x.mem (word b (u+j))=word b (PriorityRows.ids (ColumnRelative.perm old new) j) := by
    rw [fr₂ _ (Or.inl (by rw [word_exact (by have := R.map.finish;omega)];have := R.packet;omega))]
    exact rel j hj
  have low := ColumnBank.slab_low (G:=G) (N:=N) (q:=q) (r:=r) (n:=n)
  have high := ColumnBank.slab_hi (G:=G) (N:=N) (q:=q) (r:=r) (n:=n) (H:=H)
  have top : ColumnBank.slab G N q r n+ColumnCommit.words q H r n≤
      Bank.top (Bank.raw G N) q r n (2^H) := high.trans (Nat.le_add_right _ _)
  have mid := R.tapes
  have lt := R.packet
  have ml := R.oldLow
  have keysFit := R.commit.copy.dstFit
  have oldI := ColumnBank.input old S
  have XI := ColumnBank.numerical oldI keysFit (fun y yl yh => (fr₂ y (.inl (by omega))).trans
    (fr₁ y (.inl (by omega)) (.inr (by unfold Bank.raw at low;omega))))
  obtain ⟨t,k,e₃,h₃,out,fr₃⟩ := ColumnCommit.exec e (ColumnRelative.perm old new) _ A₂ R.commit ri ci XI
  have frame : Frame s t m p u d a c w cp q H r n G N := fun y hm hu hp hs hw ha hc hd =>
    (fr₃ y hs hw ha hc hd).trans ((fr₂ y hp).trans (fr₁ y hu hm))
  have bands := R.lease
  have ptrRaw : Bank.ptr G N≤Bank.raw G N := Nat.le_add_right _ _
  have rawTop : Bank.raw G N≤Bank.top (Bank.raw G N) q r n (2^H) := Bank.raw_le _ _ _ _ _
  have mU : m+n≤u := ml.trans (ptrRaw.trans (rawTop.trans mid))
  have mC : m+n≤cp := mU.trans ((Nat.le_add_right _ _).trans lt)
  have mF : m+n≤ColumnBank.slab G N q r n := ml.trans (ptrRaw.trans low)
  have mA : m+n≤a := mC.trans ((Nat.le_add_right _ _).trans bands.1)
  have mB : m+n≤c := mC.trans ((Nat.le_add_right _ _).trans bands.2.1)
  have mD : m+n≤d := mC.trans ((Nat.le_add_right _ _).trans bands.2.2.1)
  have mW : m+n≤w := mC.trans ((Nat.le_add_right _ _).trans bands.2.2.2)
  have intact : ColumnBank.Other s t G N q r n H := by
    intro y yl yh hs
    refine frame y (.inr (by omega)) (.inl (by omega)) (.inl (by omega)) hs
      (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
  have I : Position.Image t m new := iv.frame (fun y _ yh =>
    (fr₃ y (.inl (yh.trans_le mF)) (.inl (yh.trans_le mW)) (.inl (yh.trans_le mA))
      (.inl (yh.trans_le mB)) (.inl (yh.trans_le mD))).trans (fr₂ y (.inl (yh.trans_le mC))))
  have field : Planes.FieldImage e t (ColumnBank.slab G N q r n) H r n hb
      (fun i j => C.base i (new j)) := by
    intro i j
    simpa only [ColumnRelative.perm,Equiv.trans_apply,Equiv.apply_symm_apply] using out i j
  refine ⟨t,_,.seq e₁ (.seq e₂ e₃),by unfold debit;omega,I,ColumnBank.output old new empty S field intact,frame⟩

end WMI.StepTranspose.ColumnRecode
