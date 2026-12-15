import WMI.CostReducedBlock
import WMI.CostReducedInitData

/-! Real cold compaction of the gathered restricted problem. The encoded
prepared objectives (including their original penalty) are copied; the
original digit counter is not reset. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.Packed.Walk
open WMI.Cost.Merge (Frame)
open WMI.TensorPrune WMI.Cost.Wide
variable {F : Type} [Field F] {b q r n d P G : ℕ}
variable {a : Problem F r n} {s : State b} {e : F → Fin q}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def prep : List Op :=
  [.lit 130 0,.lit 131 1,.load 132 130,.load 133 131,.load 134 191,.lit 135 2,
   .alu .mul 136 132 133,.alu .add 137 136 136,.alu .add 137 137 135,
   .alu .add 137 137 133,.alu .add 140 137 133,
   .alu .mul 138 132 134,.alu .add 141 192 131,.alu .add 142 135 134,
   .alu .add 143 142 138,.alu .add 139 143 138,
   .mov 144 132,.mov 145 134,.alu .add 146 132 132,.alu .add 146 146 131,
   .mov 147 131,.mov 148 135]

def realPrep : List Op :=
  [.mov 150 192,.mov 151 139,.mov 152 146,.mov 153 134,.mov 155 131]
def dummyPrep : List Op :=
  [.mov 150 140,.alu .add 151 139 134,.mov 152 131,.mov 153 132,.mov 155 131]
def setSize : Op := .store 131 134

def materialize : Cmd := .seq (block prep) (.seq ReducedBlock.code
  (.seq (block realPrep) (.seq ReducedCopy.code (.seq (block dummyPrep) (.seq ReducedCopy.code (.op setSize))))))

def materialTicks (r k : ℕ) := 36+r*(18+14*k)+7*k+7*r

structure Loaded (s : State b) (r n k : ℕ) : Prop where
  zero : s.reg 130=word b 0
  one : s.reg 131=word b 1
  rank : s.reg 132=word b r
  original : s.reg 133=word b n
  cols : s.reg 134=word b k
  stride : s.reg 146=word b (Gather.size r)
  startObj : s.reg 139=word b (scratch r k)
  oldDummy : s.reg 140=word b (scratch r n+n)

omit [Field F] in
theorem compact_prep (I : Located.Image s e a d P G lab) :
    let u := execute prep s
    ReducedBlock.Args u (G+1) (left keep.card) (right r keep.card) r keep.card (Gather.size r) ∧
      Loaded u r n keep.card ∧ u.mem=s.mem := by
  let u := execute prep s
  have h132 : u.reg 132=word b r := I.data.h₀
  have h133 : u.reg 133=word b n := I.data.h₁
  have h134 : u.reg 134=word b keep.card := by
    change s.mem (s.reg 191)=_
    rw [I.profile,I.data.count]
  have h136 : u.reg 136=word b (r*n) := by
    change Bin.eval .mul (u.reg 132) (u.reg 133)=_
    rw [h132,h133,wMul]
  have h138 : u.reg 138=word b (r*keep.card) := by
    change Bin.eval .mul (u.reg 132) (u.reg 134)=_
    rw [h132,h134,wMul]
  have h140 : u.reg 140=word b (scratch r n+n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add (u.reg 136)
      (u.reg 136)) (word b 2)) (u.reg 133)) (u.reg 133)=_
    rw [h136,h133,wAdd,wAdd,wAdd,wAdd]
    unfold scratch right left
    congr 1
    omega
  have h141 : u.reg 141=word b (G+1) := by
    change Bin.eval .add (s.reg 192) (word b 1)=_
    rw [I.columns,wAdd]
  have h142 : u.reg 142=word b (left keep.card) := by
    change Bin.eval .add (word b 2) (u.reg 134)=_
    rw [h134,wAdd]
    rfl
  have h143 : u.reg 143=word b (right r keep.card) := by
    change Bin.eval .add (u.reg 142) (u.reg 138)=_
    rw [h142,h138,wAdd]
    rfl
  have h139 : u.reg 139=word b (scratch r keep.card) := by
    change Bin.eval .add (u.reg 143) (u.reg 138)=_
    rw [h143,h138,wAdd]
    rfl
  have h146 : u.reg 146=word b (Gather.size r) := by
    change Bin.eval .add (Bin.eval .add (u.reg 132) (u.reg 132)) (word b 1)=_
    rw [h132,wAdd,wAdd,Gather.size,Nat.two_mul]
    congr 1
    omega
  exact ⟨⟨h141,h142,h143,h132,h134,h146,rfl,rfl⟩,
    ⟨rfl,rfl,h132,h133,h134,h146,h139,h140⟩,rfl⟩

theorem keep_load {t : State b} {k : ℕ} (L : Loaded s r n k)
    (H : ∀ z : Reg, t.reg z=s.reg z) : Loaded t r n k :=
  ⟨(H _).trans L.zero,(H _).trans L.one,(H _).trans L.rank,(H _).trans L.original,
    (H _).trans L.cols,(H _).trans L.stride,(H _).trans L.startObj,(H _).trans L.oldDummy⟩

private theorem copy_saves (z : Reg) (h : z.val<150 ∨ 155<z.val) :
    Rows.saves z ReducedCopy.code=true := ReducedBlock.copy_saved z h

omit [Field F] in
theorem material_exec (I : Located.Image s e a d P G lab) (hr : 0<r)
    (space : scratch r keep.card+keep.card+r≤scratch r n) :
    ∃ t, Exec materialize s (materialTicks r keep.card) t ∧ Prepared t e a d lab ∧
      (∀ z : Reg, 190≤z.val → t.reg z=s.reg z) ∧
      (∀ z : Word b, scratch r keep.card+keep.card+r≤z.val → t.mem z=s.mem z) := by
  let k := keep.card
  let L := Cold.left k
  let Q := Cold.right r k
  let W := scratch r k
  let D := scratch r n+n
  have fold : Q+r*k=W := rfl
  have lf : L+r*k=Q := rfl
  have sep : W+k+r≤scratch r n := space
  have Iorig := I.room.original
  have Iprof := I.room.profile
  have Ifit : G+Gather.size r*k<2^b := I.room.endFit
  have Gbound : scratch r n+n+r≤G := by omega
  have kfit : k<2^b := by omega
  have rfit : r<2^b := by omega
  have loW : 2≤W := by unfold W scratch right left;omega
  have hOne : 1<2^b := by omega
  have stridePos : 0<Gather.size r := by unfold Gather.size;omega
  let u := execute prep s
  obtain ⟨A,AL,um⟩ := compact_prep I
  have srcFit (i : ℕ) (hi : i<r) (j : ℕ) (hj : j<k) :
      G+1+2*i+j*Gather.size r+1<2^b := by
    have H := Nat.mul_le_mul_right (Gather.size r) (show j+1≤k by omega)
    rw [Nat.succ_mul,Nat.mul_comm k (Gather.size r)] at H
    have H' : 1+2*i+1≤Gather.size r := by unfold Gather.size;omega
    omega
  have R : ReducedBlock.Room b (G+1) L Q r k (Gather.size r) :=
    ⟨srcFit,by omega,by omega,lf.le,rfit,kfit,stridePos⟩
  obtain ⟨v,hv,fv,vm⟩ := ReducedBlock.run A R
  have vKeep (z : Reg) (hz : z.val<141 ∨ 155<z.val) : v.reg z=u.reg z :=
    Rows.saved hv z (ReducedBlock.saves z hz)
  have Gv : v.reg 192=word b G := (vKeep _ (by decide)).trans I.columns
  let x := execute realPrep v
  have AX : ReducedCopy.Args x G W (Gather.size r) k :=
    ⟨Gv,(vKeep _ (by decide)).trans AL.startObj,(Rows.saved hv 146 ReducedBlock.stride_saves).trans AL.stride,
      (vKeep _ (by decide)).trans AL.cols,(vKeep _ (by decide)).trans AL.one⟩
  have RX : ReducedCopy.Room b G W (Gather.size r) k :=
    ⟨fun j hj => by have := srcFit 0 hr j hj;omega,by omega,kfit,stridePos,fun _ _ => .inr (by omega)⟩
  obtain ⟨y,hy,yf,_,yo⟩ := ReducedCopy.copy AX RX
  have yKeep (z : Reg) (hz : z.val<150 ∨ 155<z.val) : y.reg z=v.reg z := by
    have hne (a : Reg) (ha : 150≤a.val∧a.val≤155) : z≠a := by intro E;rw [E] at hz;omega
    rw [Rows.saved hy z (copy_saves z hz)]
    simp [x,realPrep,Op.exec,State.put,hne 150 (by decide),hne 151 (by decide),
      hne 152 (by decide),hne 153 (by decide),hne 155 (by decide)]
  let z := execute dummyPrep y
  have AZ : ReducedCopy.Args z D (W+k) 1 r := by
    refine ⟨(yKeep _ (by decide)).trans ((vKeep _ (by decide)).trans AL.oldDummy),?_,
      (yKeep _ (by decide)).trans ((vKeep _ (by decide)).trans AL.one),
      (yKeep _ (by decide)).trans ((vKeep _ (by decide)).trans AL.rank),
      (yKeep _ (by decide)).trans ((vKeep _ (by decide)).trans AL.one)⟩
    change Bin.eval .add (y.reg 139) (y.reg 134)=_
    rw [yKeep _ (by decide),yKeep _ (by decide),vKeep _ (by decide),vKeep _ (by decide),
      AL.startObj,AL.cols,wAdd]
  have RZ : ReducedCopy.Room b D (W+k) 1 r := by
    refine ⟨?_,by omega,rfit,by decide,fun _ _ => .inr (by omega)⟩
    intro j hj
    rw [Nat.mul_one]
    dsimp [D]
    omega
  obtain ⟨o,ho,ofr,_,oc⟩ := ReducedCopy.copy AZ RZ
  have oKeep (r : Reg) (hr : r.val<150 ∨ 155<r.val) : o.reg r=y.reg r := by
    have hne (a : Reg) (ha : 150≤a.val∧a.val≤155) : r≠a := by intro E;rw [E] at hr;omega
    rw [Rows.saved ho r (copy_saves r hr)]
    simp [z,dummyPrep,Op.exec,State.put,hne 150 (by decide),hne 151 (by decide),
      hne 152 (by decide),hne 153 (by decide),hne 155 (by decide)]
  let t := setSize.exec o
  have tmem : t.mem=(o.write (word b 1) (word b k)).mem := by
    change (o.write (o.reg 131) (o.reg 134)).mem=_
    rw [oKeep _ (by decide),oKeep _ (by decide),yKeep _ (by decide),yKeep _ (by decide),
      vKeep _ (by decide),vKeep _ (by decide),AL.one,AL.cols]
  have xmem : x.mem=v.mem := rfl
  have zmem : z.mem=y.mem := rfl
  have E : Exec materialize s _ t :=
    .seq (block_exec _ _) (.seq hv (.seq (block_exec _ _) (.seq hy (.seq (block_exec _ _) (.seq ho .op)))))
  have E' : Exec materialize s (materialTicks r k) t := by
    unfold materialTicks
    unfold k at *
    rw [show prep.length=22 from rfl,show realPrep.length=5 from rfl,show dummyPrep.length=5 from rfl] at E
    convert E using 1
    omega
  change ReducedBlock.BothFrame u v L Q (r*k) at fv
  have framev : ∀ x : Word b, x.val<L ∨ W≤x.val → v.mem x=s.mem x :=
    fun x h => (fv _ (by omega) (by omega)).trans (congrFun um x)
  have watch (j : ℕ) (hf : j<2^b) (h : W+k+r≤j) :
      t.mem (word b j)=s.mem (word b j) := by
    have hne : word b j≠word b 1 := by
      intro ee
      have hJ := congrArg Fin.val ee
      rw [word_exact hf,word_exact hOne] at hJ
      omega
    rw [tmem,State.write_ne _ _ hne,ofr _ (Or.inr (by rw [word_exact hf];omega)),zmem,
      yf _ (Or.inr (by rw [word_exact hf];omega)),xmem,framev _ (.inr (by rw [word_exact hf];omega))]
  refine ⟨t,E',⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have hne : word b 0≠word b 1 := Ne.symm (wNonzero hOne (by decide))
    rw [tmem,State.write_ne _ _ hne,ofr _ (.inl (by rw [word_exact (by omega)];omega)),zmem,
      yf _ (.inl (by rw [word_exact (by omega)];omega)),xmem,framev _ (.inl (by rw [word_exact (by omega)];unfold L left;omega))]
    exact I.data.h₀
  · rw [tmem,State.write_eq]
  · intro j
    have hj := j.isLt
    have hjFit : W+j.val<2^b := by omega
    have hne : word b (W+j.val)≠word b 1 := by
      intro H
      have h' := congrArg Fin.val H
      rw [word_exact hjFit,word_exact hOne] at h'
      omega
    rw [tmem,State.write_ne _ _ hne,ofr _ (.inl (by rw [word_exact hjFit];omega)),zmem,yo _ hj,
      xmem,framev _ (.inr (by have := srcFit 0 hr j.val hj;rw [word_exact (by omega)];omega))]
    simpa [Gather.obj,Nat.mul_comm j.val (Gather.size r)] using I.data.obj j
  · intro j
    have hj := j.isLt
    have hjFit : W+k+j.val<2^b := by omega
    have hne : word b (W+k+j.val)≠word b 1 := by
      intro H
      have h' := congrArg Fin.val H
      rw [word_exact hjFit,word_exact hOne] at h'
      omega
    rw [tmem,State.write_ne _ _ hne,oc _ hj,zmem]
    have hd : D+j.val<2^b := by unfold D;omega
    rw [Nat.mul_one,yf _ (.inr (by rw [word_exact hd];dsimp [D];omega)),
      xmem,framev _ (.inr (by rw [word_exact hd];dsimp [D];omega))]
    exact I.data.dummy j
  · intro a' j
    have hm := Nat.mul_le_mul_right k (show a'.val+1≤r from a'.isLt)
    have hj := j.isLt
    rw [Nat.succ_mul] at hm
    change t.mem (word b (L+(a'.val*k+j.val)))=_
    have hlf : L+(a'.val*k+j.val)<2^b := by omega
    have hne : word b (L+(a'.val*k+j.val))≠word b 1 := by
      intro H
      have hh := congrArg Fin.val H
      rw [word_exact hlf,word_exact hOne] at hh
      unfold L left at hh
      omega
    rw [tmem,State.write_ne _ _ hne,ofr _ (.inl (by rw [word_exact hlf];omega)),zmem,
      yf _ (.inl (by rw [word_exact hlf];omega)),xmem,←Nat.add_assoc,
      (vm a'.val a'.isLt j.val hj).1,um]
    simpa [Gather.cells,Gather.obj,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_comm j.val (Gather.size r)] using I.data.left j a'
  · intro a' j
    have hm := Nat.mul_le_mul_right k (show a'.val+1≤r from a'.isLt)
    have hj := j.isLt
    rw [Nat.succ_mul] at hm
    change t.mem (word b (Q+(a'.val*k+j.val)))=_
    have hlf : Q+(a'.val*k+j.val)<2^b := by omega
    have hne : word b (Q+(a'.val*k+j.val))≠word b 1 := by
      intro H
      have hh := congrArg Fin.val H
      rw [word_exact hlf,word_exact hOne] at hh
      unfold Q right left at hh
      omega
    rw [tmem,State.write_ne _ _ hne,ofr _ (.inl (by rw [word_exact hlf];omega)),zmem,
      yf _ (.inl (by rw [word_exact hlf];omega)),xmem,←Nat.add_assoc,
      (vm a'.val a'.isLt j.val hj).2,um]
    simpa [Gather.cells,Gather.obj,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_comm j.val (Gather.size r)] using I.data.right j a'
  · intro x hx
    have pKeep (z : Reg) (hz : 190≤z.val) : u.reg z=s.reg z := by
      have ne (j : Reg) (hj : j.val≤148) : z≠j := fun e => by rw [e] at hz;omega
      simp [u,prep,Op.exec,State.put,ne 130 (by decide),ne 131 (by decide),ne 132 (by decide),
        ne 133 (by decide),ne 134 (by decide),ne 135 (by decide),ne 136 (by decide),
        ne 137 (by decide),ne 138 (by decide),ne 139 (by decide),ne 140 (by decide),
        ne 141 (by decide),ne 142 (by decide),ne 143 (by decide),ne 144 (by decide),
        ne 145 (by decide),ne 146 (by decide),ne 147 (by decide),ne 148 (by decide)]
    exact (oKeep x (.inr (by omega))).trans ((yKeep x (.inr (by omega))).trans
      ((vKeep x (.inr (by omega))).trans (pKeep x hx)))
  · intro z hz
    simpa only [word_round] using watch z.val z.isLt hz

end WMI.Cost.WideOuter.Reduced
