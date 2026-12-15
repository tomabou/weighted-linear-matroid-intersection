import WMI.TensorGatherSetup
import WMI.TensorGaussImage

/-! Physical connection from the native selector to the native Gauss
image. The selector is executed, its actual row tape is consumed, and
the augmented square is placed immediately after its two ROM banks.
Nothing reads a supplied square minor, row list, or inverse. -/
namespace WMI.TensorPrune.AugmentBridge
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.PivotCache.FieldInit (span times inverse)
open WMI.PivotCache.Append (Inverses)
open WMI.TensorPrune.GatherSetup WMI.Cost.Merge

variable {F : Type} [Field F] {b q w h k tape : ℕ} {s t : State b} {e : F ≃ Fin q}

def augmentedAt (q w h k : ℕ) := romAt w h k+2*span q

def park : List Op := [.mov 238 173,.mov 239 176]

def prepare (q : ℕ) : List Op :=
  [.mov 163 202,.alu .add 160 202 202,.alu .add 160 238 160,.alu .mul 164 239 202,
    .alu .add 161 164 164,.alu .add 161 160 161,.alu .add 161 161 202,
    .alu .add 161 161 164,.alu .add 161 161 239,.alu .add 165 161 239,
    .lit 166 (2*span q),.alu .add 162 165 166,.mov 240 162,
    .lit 166 (q*q+q*q),.alu .add 174 165 166,
    .lit 166 (span q),.alu .add 175 165 166,
    .lit 166 (q*q+q*q+q*q),.alu .add 188 175 166]

def restore : List Op := [.mov 162 240]

def extend (e : F ≃ Fin q) : Cmd := .seq (block (prepare q))
  (.seq (Augment.code e) (block restore))

def command (e : F ≃ Fin q) : Cmd := .seq (block park) (.seq (minorCode e) (extend e))

structure Pointers (s : State b) (q w h k : ℕ) : Prop where
  matrix : s.reg 162=word b (augmentedAt q w h k)
  mul : s.reg 174=word b (geo q w h k).times
  sub : s.reg 175=word b (geo q w h k).minus
  inv : s.reg 188=word b (geo q w h k).inv
  width : s.reg 163=word b k
  work : s.reg 238=word b w
  height : s.reg 239=word b h

structure ROM (e : F ≃ Fin q) (s : State b) (w h k : ℕ) : Prop where
  mul : Table e (·*·) s (geo q w h k).times
  sub : Table e (·-·) s (geo q w h k).minus
  inv : Inverses e s (geo q w h k).inv

theorem prepare_exec (W : s.reg 238=word b w) (H : s.reg 239=word b h)
    (K : s.reg 202=word b k) :
    let v := execute (prepare q) s
    Exec (block (prepare q)) s 19 v ∧
      Augment.Args v (sourceAt w k) (outputAt w h k) (augmentedAt q w h k) k ∧
      Pointers v q w h k ∧ v.reg 240=word b (augmentedAt q w h k) ∧ v.mem=s.mem := by
  intro v
  have hs : v.reg 160=word b (sourceAt w k) := by
    change Bin.eval .add (s.reg 238) (Bin.eval .add (s.reg 202) (s.reg 202))=_
    rw [W,K,wAdd,wAdd,sourceAt,Nat.two_mul]
  have hk : v.reg 164=word b (h*k) := by
    change Bin.eval .mul (s.reg 239) (s.reg 202)=_
    rw [H,K,wMul]
  have ht : v.reg 161=word b (outputAt w h k) := by
    change Bin.eval .add (Bin.eval .add
      (Bin.eval .add (Bin.eval .add (v.reg 160) (Bin.eval .add (v.reg 164) (v.reg 164)))
        (s.reg 202)) (v.reg 164)) (s.reg 239)=_
    rw [hs,hk,K,H,wAdd,wAdd,wAdd,wAdd,wAdd,outputAt,indexAt,pivotAt,scratchAt,Nat.two_mul]
    congr 1; ring
  have rp : v.reg 165=word b (romAt w h k) := by
    change Bin.eval .add (v.reg 161) (s.reg 239)=_
    rw [ht,H,wAdd]
    rfl
  have out : v.reg 162=word b (augmentedAt q w h k) := by
    change Bin.eval .add (v.reg 165) (word b (2*span q))=_
    rw [rp,wAdd]
    rfl
  have pm : v.reg 174=word b (geo q w h k).times := by
    change Bin.eval .add (v.reg 165) (word b (q*q+q*q))=_
    rw [rp,wAdd]
    rfl
  have ps : v.reg 175=word b (geo q w h k).minus := by
    change Bin.eval .add (v.reg 165) (word b (span q))=_
    rw [rp,wAdd]
    rfl
  have pi : v.reg 188=word b (geo q w h k).inv := by
    change Bin.eval .add (v.reg 175) (word b (q*q+q*q+q*q))=_
    rw [ps,wAdd]
    rfl
  exact ⟨block_exec _ _,⟨hs,ht,out,K⟩,⟨out,pm,ps,pi,K,W,H⟩,out,rfl⟩

set_option maxRecDepth 1024 in
theorem prepare_saves (q : ℕ) (z : Reg)
    (h : z.val<160 ∨ (166<z.val∧z≠174∧z≠175∧z≠188∧z≠240)) :
    Rows.saves z (block (prepare q)) = true := by
  have hn (a : Reg) (ha : 160≤a.val∧a.val≤166) : z≠a := by intro x;subst a;omega
  have hn' (a : Reg) (ha : a=174∨a=175∨a=188∨a=240) : z≠a := by
    intro eq
    subst a
    rcases ha with eq|eq|eq|eq <;> subst z <;> (rcases h with h|h <;> contradiction)
  simp [prepare,block,Rows.saves,Rows.silent,hn 160 (by decide),hn 161 (by decide),hn 162 (by decide),
    hn 163 (by decide),hn 164 (by decide),hn 165 (by decide),hn 166 (by decide),
    hn' 174 (by decide),hn' 175 (by decide),hn' 188 (by decide),hn' 240 (by decide)]

theorem ROM.frame (H : ROM e s w h k)
    (fit : augmentedAt q w h k≤2^b)
    (fr : ∀ a : Word b, romAt w h k≤a.val → a.val<augmentedAt q w h k → t.mem a=s.mem a) :
    ROM e t w h k := by
  have endpoint := fit
  unfold augmentedAt span at endpoint
  have eqm : (geo q w h k).times = romAt w h k+(q*q+q*q) := rfl
  have eqs : (geo q w h k).minus = romAt w h k+span q := rfl
  have eqi : (geo q w h k).inv = romAt w h k+span q+(q*q+q*q+q*q) := rfl
  have aux {x : ℕ} {op : F → F → F} (H : Table e op s x)
      (lo : romAt w h k≤x) (hi : x+q*q≤augmentedAt q w h k) : Table e op t x := by
    intro a c
    have ha := (e a).isLt
    have hc := (e c).isLt
    have hd := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at hd
    have hx : WMI.PivotCache.Word.address q x (e a).val (e c).val < 2^b := by unfold WMI.PivotCache.Word.address;omega
    rw [fr _ (by rw [word_exact hx];unfold WMI.PivotCache.Word.address;omega)
      (by rw [word_exact hx];unfold WMI.PivotCache.Word.address;omega)]
    exact H _ _
  refine ⟨aux H.mul (by rw [eqm];omega) (by rw [eqm];unfold augmentedAt span;omega),
    aux H.sub (by rw [eqs];omega) (by rw [eqs];unfold augmentedAt span;omega),?_⟩
  intro a
  have ha := (e a).isLt
  have haddr : (geo q w h k).inv+(e a).val < 2^b := by rw [eqi];unfold span;omega
  rw [fr _ (by rw [word_exact haddr,eqi];omega)
    (by rw [word_exact haddr,eqi];unfold augmentedAt span;omega)]
  exact H.inv a

def High (s t : State b) : Prop :=
  ∀ z : Reg, 220≤z.val → z.val≤237 → t.reg z=s.reg z

theorem minor_high_saves (e : F ≃ Fin q) (z : Reg)
    (h : 220≤z.val ∧ z≠250 ∧ z≠251) : Rows.saves z (minorCode e) = true := by
  have hn (r : Reg) (hr : r.val<220) : z≠r := by intro eq;subst r;omega
  simp [minorCode,anchor,returnAnchors,minorPrep,block,Rows.saves,Rows.silent,
    rom_saves e (z:=z) (Or.inr (by omega : 97<z.val)),minor_saves e (z:=z) (by omega),h.2.1,h.2.2,
    hn 94 (by decide),hn 95 (by decide),hn 171 (by decide),hn 172 (by decide),
    hn 174 (by decide),hn 175 (by decide),hn 176 (by decide),hn 188 (by decide),
    hn 202 (by decide),hn 203 (by decide),hn 210 (by decide),hn 211 (by decide),hn 212 (by decide),
    hn 213 (by decide),hn 214 (by decide),hn 215 (by decide),hn 216 (by decide),hn 217 (by decide),
    hn 218 (by decide)]



private theorem input_tape_same {xs : List ℕ} {p : ℕ} (m : t.mem=s.mem)
    (H : WMI.Cost.Merge.Tape s p xs) : WMI.Cost.Merge.Tape t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨by rw [m]; exact H.1,ih H.2⟩

/-- The same native selector command as GatherSetup.run_minor, but
retain explicitly the ROM witnesses needed by the inversion pass. -/
theorem minor_with_rom [DecidableEq F] (e : F ≃ Fin q) {xs : List ℕ}
    (M : Matrix (Fin h) (Fin xs.length) F) (hM : LinearIndependent F M.col)
    (W : s.reg 173=word b w) (T : s.reg 175=word b tape) (H : s.reg 176=word b h)
    (C : Counted s tape xs)
    (R : SelectLoop.Room b q xs.length (geo q w h xs.length) h)
    (hfit : augmentedAt q w h xs.length≤2^b)
    (input : SelectLoop.Read e s (geo q w h xs.length) M.row) :
    ∃ (u : State b) (n : ℕ) (p : Fin xs.length → Fin h),
      Exec (minorCode e) s n u ∧ n≤SelectLoop.ticks xs.length h h+8*span q+26 ∧
      Function.Injective p ∧ Augment.Tape u (outputAt w h xs.length) p ∧
      (M.submatrix p id).det≠0 ∧ u.reg 202=word b xs.length ∧
      u.reg 171=s.reg 171 ∧ u.reg 172=s.reg 172 ∧
      (∀ z : Reg, 220≤z.val ∧ z≠250 ∧ z≠251 → u.reg z=s.reg z) ∧
      ROM e u w h xs.length ∧
      Frame s u (scratchAt w h xs.length) (augmentedAt q w h xs.length-scratchAt w h xs.length) := by
  let a := execute anchor s
  let t₀ := execute (minorPrep q) a
  let g := geo q w h xs.length
  have ca : Counted a tape xs := ⟨C.1,input_tape_same (s:=s) (t:=a) rfl C.2⟩
  obtain ⟨hA,h95,m0⟩ := minor_prep (s:=a) (show a.reg 173=_ from W)
    (show a.reg 175=_ from T) (show a.reg 176=_ from H) ca
  obtain ⟨v,rv,rm,rs,ri,rf⟩ := rom_exec e h95 hA.sub hfit
  have keep (z : Reg) (hz : 97<z.val) : v.reg z=t₀.reg z :=
    Rows.saved rv z (rom_saves e (.inr hz))
  have Av : SelectLoop.Setup (q:=q) (d:=xs.length) v g 0 0 h := by
    exact ⟨(keep 210 (by decide)).trans hA.srcPtr,(keep 211 (by decide)).trans hA.candidate,
      (keep 212 (by decide)).trans hA.history,(keep 213 (by decide)).trans hA.indices,
      (keep 214 (by decide)).trans hA.chosen,(keep 215 (by decide)).trans hA.width,
      (keep 216 (by decide)).trans hA.left,(keep 217 (by decide)).trans hA.index,
      (keep 202 (by decide)).trans hA.active,(keep 203 (by decide)).trans hA.one,
      (keep 174 (by decide)).trans hA.mul,(keep 175 (by decide)).trans hA.sub,
      (keep 176 (by decide)).trans hA.alphabet,(keep 188 (by decide)).trans hA.inv⟩
  have scratchLo : scratchAt w h xs.length≤romAt w h xs.length := by
    unfold romAt outputAt indexAt pivotAt
    omega
  have srcBound : ∀ i : Fin h, ∀ j<xs.length,
      g.source+i.val*xs.length+j<scratchAt w h xs.length := by
    intro i j hj
    have hm := Nat.mul_le_mul_right xs.length (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hm
    have ha := R.a₀
    change g.source+h*xs.length≤scratchAt w h xs.length at ha
    omega
  have m0' : t₀.mem=s.mem := m0
  have readV : SelectLoop.Read e v g M.row := by
    intro i
    apply ElimRAM.cells_frame e _ (input i)
    intro j hj
    rw [List.length_ofFn] at hj
    have hl := (srcBound i j hj).trans_le scratchLo
    have hw : g.source+i.val*xs.length+j<2^b := by unfold augmentedAt at hfit; omega
    rw [rf _ (Or.inl (by rw [word_exact hw];exact hl)),m0']
  obtain ⟨z,n,p,run,hcost,frame,inj,out,chosen,det⟩ :=
    SelectLoop.minor_exec e M hM Av R (le_rfl : h≤g.cap) rm rs ri readV
  let u := execute returnAnchors z
  have initExec : Exec (block (anchor++minorPrep q)) s 23 t₀ := by
    rw [show t₀=execute (anchor++minorPrep q) s by simp [t₀,a,execute_append]]
    exact block_exec _ _
  have exec₀ : Exec (minorCode e) s (23+((8*span q+1)+(n+2))) u :=
    .seq initExec (.seq rv (.seq run (block_exec _ _)))
  have ml : u.mem=z.mem := rfl
  have rr : ROM e v w h xs.length := ⟨rm,rs,ri⟩
  have tableFrame : ROM e u w h xs.length := rr.frame hfit (fun a ha _ => by
    rw [ml];exact frame a (.inr ha))
  have anchorGet (z' : Reg) (hi : 218<z'.val) : z.reg z'=t₀.reg z' :=
    (Rows.saved run z' (minor_saves e hi)).trans (keep z' (by omega))
  refine ⟨u,_,p,exec₀,?_,inj,out,det,chosen,anchorGet 250 (by decide),anchorGet 251 (by decide),
    fun x hx => Rows.saved exec₀ x (minor_high_saves e x hx),tableFrame,?_⟩
  · change n≤SelectLoop.ticks xs.length h h at hcost
    omega
  · intro z' hz
    have slo : g.scratch=scratchAt w h xs.length := rfl
    have hi : g.out+g.cap=romAt w h xs.length := rfl
    have h' : z'.val<g.scratch ∨ g.out+g.cap≤z'.val := by
      rw [slo,hi]
      unfold augmentedAt at hz
      omega
    rw [ml,frame z' h',rf z' (by unfold augmentedAt at hz;omega),m0']


theorem extend_saves (e : F ≃ Fin q) (z : Reg)
    (h : z=171 ∨ z=172 ∨ (220≤z.val ∧ z.val≤237)) :
    Rows.saves z (extend e) = true := by
  have hz : 170<z.val ∧ z.val<238 := by
    rcases h with h|h|h
    · subst z; decide
    · subst z; decide
    · omega
  have hp : Augment.Preserved z := by
    rcases h with h|h|h
    · subst z; unfold Augment.Preserved; decide
    · subst z; unfold Augment.Preserved; decide
    · unfold Augment.Preserved;omega
  have ne (a : Reg) (ha : a.val<171 ∨ a.val=174 ∨ a.val=175 ∨ a.val=188 ∨ 237<a.val) : z≠a := by
    intro eq
    subst a
    rcases h with h|h|h
    · subst z; contradiction
    · subst z; contradiction
    · omega
  simp [extend,restore,block,Rows.saves,Rows.silent,Augment.saves e z hp,
    prepare_saves q z (Or.inr ⟨by omega,ne 174 (by decide),ne 175 (by decide),
      ne 188 (by decide),ne 240 (by decide)⟩),ne 162 (by decide)]

theorem extend_exec (e : F ≃ Fin q) (M : Matrix (Fin h) (Fin k) F) (sel : Fin k → Fin h)
    (W : s.reg 238=word b w) (H : s.reg 239=word b h) (K : s.reg 202=word b k)
    (R : Augment.Room b (sourceAt w k) (outputAt w h k) (augmentedAt q w h k) h k)
    (read : Augment.MatrixImage e s (sourceAt w k) M) (T : Augment.Tape s (outputAt w h k) sel)
    (tables : ROM e s w h k) :
    ∃ t, Exec (extend e) s (20+Augment.ticks k) t ∧
      Augment.Image e t (augmentedAt q w h k) M sel ∧ Pointers t q w h k ∧ ROM e t w h k ∧
      Augment.MatrixImage e t (sourceAt w k) M ∧ Augment.Tape t (outputAt w h k) sel ∧
      WMI.PivotCache.Gather.Outside s t (augmentedAt q w h k) (k*(2*k)) := by
  let a := execute (prepare q) s
  obtain ⟨pa,A,pin,base,mem⟩ := prepare_exec (q:=q) W H K
  obtain ⟨u,run,frame,old,tape,aug⟩ := Augment.exec e A R M sel
    (show Augment.MatrixImage e a (sourceAt w k) M from read)
    (show Augment.Tape a (outputAt w h k) sel from T)
  let t := execute restore u
  have keep (z : Reg) (hz : Augment.Preserved z) :=
    Rows.saved run z (Augment.saves e z hz)
  have final : Pointers t q w h k :=
    ⟨(keep 240 (by unfold Augment.Preserved; decide)).trans base,(keep 174 (by unfold Augment.Preserved; decide)).trans pin.mul,
      (keep 175 (by unfold Augment.Preserved; decide)).trans pin.sub,(keep 188 (by unfold Augment.Preserved; decide)).trans pin.inv,
      (keep 163 (by unfold Augment.Preserved; decide)).trans pin.width,
      (keep 238 (by unfold Augment.Preserved; decide)).trans pin.work,
      (keep 239 (by unfold Augment.Preserved; decide)).trans pin.height⟩
  have fit : augmentedAt q w h k≤2^b := (Nat.le_add_right _ _).trans R.outputFit
  have T' : ROM e t w h k := tables.frame fit (fun x _ hi => frame x (.inl hi))
  exact ⟨t,by
    rw [show 20+Augment.ticks k = 19+(Augment.ticks k+1) by omega]
    exact .seq pa (.seq run (block_exec _ _)),aug,final,T',old,tape,frame⟩

def bound (q h k : ℕ) := SelectLoop.ticks k h h+8*span q+48+Augment.ticks k

/-- End-to-end selected minor and identity, starting with the real
row-major skinny matrix memory. The selected row indices are output,
not hypotheses to this theorem. -/
theorem exec [DecidableEq F] (e : F ≃ Fin q) {xs : List ℕ}
    (M : Matrix (Fin h) (Fin xs.length) F) (hM : LinearIndependent F M.col)
    (W : s.reg 173=word b w) (T : s.reg 175=word b tape) (H : s.reg 176=word b h)
    (C : Counted s tape xs)
    (R : SelectLoop.Room b q xs.length (geo q w h xs.length) h)
    (hfit : augmentedAt q w h xs.length+xs.length*(2*xs.length)≤2^b)
    (input : SelectLoop.Read e s (geo q w h xs.length) M.row) :
    ∃ (t : State b) (cost : ℕ) (sel : Fin xs.length → Fin h),
      Exec (command e) s cost t ∧ cost≤bound q h xs.length ∧ Function.Injective sel ∧
      Augment.Tape t (outputAt w h xs.length) sel ∧
      GaussImage.Holds e t (augmentedAt q w h xs.length) (Augment.Selected M sel) 1 ∧
      Gauss.Good (Augment.Selected M sel) (Augment.Selected M sel) 1 0 ∧
      Pointers t q w h xs.length ∧ ROM e t w h xs.length ∧
      t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧ High s t ∧
      Frame s t (scratchAt w h xs.length)
        (augmentedAt q w h xs.length+xs.length*(2*xs.length)-scratchAt w h xs.length) := by
  let a := execute park s
  let k := xs.length
  let g := geo q w h k
  have C' : Counted a tape xs := ⟨C.1,input_tape_same (s:=s) (t:=a) rfl C.2⟩
  have fit : augmentedAt q w h k≤2^b := (Nat.le_add_right _ _).trans hfit
  have inputA : SelectLoop.Read e a g M.row := by
    intro i
    exact Cells.congr (s:=s) (t:=a) rfl (input i)
  obtain ⟨v,n,sel,run,budget,inj,taped,det,chosen,h171,h172,reg,rom,fr⟩ :=
    minor_with_rom e M hM (show a.reg 173=_ from W) (show a.reg 175=_ from T)
      (show a.reg 176=_ from H) C' R fit inputA
  have le : k≤h := by
    simpa using (Fintype.card_le_of_injective sel inj)
  have srcBound : sourceAt w k+h*k≤scratchAt w h k := R.a₀
  have tapeBound : outputAt w h k+k≤romAt w h k := by unfold romAt;omega
  have lo : scratchAt w h k≤augmentedAt q w h k := by
    unfold augmentedAt romAt outputAt indexAt pivotAt
    omega
  have srcFit : sourceAt w k+h*k≤2^b := srcBound.trans (lo.trans fit)
  have tapeFit : outputAt w h k+k≤2^b := tapeBound.trans (by unfold augmentedAt at fit;omega)
  have space : Augment.Room b (sourceAt w k) (outputAt w h k) (augmentedAt q w h k) h k :=
    ⟨srcFit,tapeFit,hfit,Or.inl (srcBound.trans lo),
      Or.inl (tapeBound.trans (by unfold augmentedAt;omega)),R.dFit,R.oneFit⟩
  have read : Augment.MatrixImage e v (sourceAt w k) M := by
    intro i j
    have hi := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have hj : j.val<k := j.isLt
    have hx : sourceAt w k+i.val*k+j.val<scratchAt w h k :=
      (Nat.add_lt_add_left hj (sourceAt w k+i.val*k)).trans_le
        (by simpa only [Nat.add_assoc] using ((Nat.add_le_add_left hi (sourceAt w k)).trans srcBound))
    have haddr : sourceAt w k+i.val*k+j.val<2^b := hx.trans_le (lo.trans fit)
    have frA := fr (word b (sourceAt w k+i.val*k+j.val)) (Or.inl
      (by rw [word_exact haddr]; exact hx))
    change v.mem (word b (sourceAt w k+i.val*k+j.val)) = _
    rw [frA]
    change s.mem (word b (sourceAt w k+i.val*k+j.val)) = _
    let j' : Fin (List.ofFn (M.row i)).length := ⟨j.val,by simp⟩
    simpa [geo,j',k] using GaussReduce.cell (input i) j'
  obtain ⟨t,ex,img,ptr,rom',_,tape',out⟩ :=
    extend_exec e M sel ((reg 238 (by decide)).trans W) ((reg 239 (by decide)).trans H)
      chosen space read taped rom
  have runAll : Exec (command e) s (2+(n+(20+Augment.ticks k))) t :=
    .seq (block_exec _ _) (.seq run ex)
  refine ⟨t,_,sel,runAll,?_,inj,tape',GaussImage.of_augment img,
    Gauss.Good.start _ det,ptr,rom',?_,?_,?_,?_⟩
  · change n≤SelectLoop.ticks k h h+8*span q+26 at budget
    change 2+(n+(20+Augment.ticks k)) ≤ bound q h k
    unfold bound
    omega
  · exact (Rows.saved ex 171 (extend_saves e 171 (by decide))).trans h171
  · exact (Rows.saved ex 172 (extend_saves e 172 (by decide))).trans h172
  · intro z l r
    have ne250 : z≠250 := by intro eq;subst z;omega
    have ne251 : z≠251 := by intro eq;subst z;omega
    have eq := Rows.saved ex z (extend_saves e z (Or.inr (Or.inr ⟨l,r⟩)))
    rw [eq,reg z ⟨l,ne250,ne251⟩]
    have h₁ : z≠238 := by intro eq;subst z;omega
    have h₂ : z≠239 := by intro eq;subst z;omega
    exact Rows.saved (block_exec park s) z (by simp [park,block,Rows.saves,Rows.silent,h₁,h₂])
  · intro z hz
    change z.val<scratchAt w h k ∨
      scratchAt w h k+(augmentedAt q w h k+k*(2*k)-scratchAt w h k)≤z.val at hz
    rw [Nat.add_sub_of_le (lo.trans (Nat.le_add_right _ _))] at hz
    have hOut : z.val<augmentedAt q w h k ∨ augmentedAt q w h k+k*(2*k)≤z.val :=
      hz.imp (fun h => h.trans_le lo) id
    have hFr : z.val<scratchAt w h k ∨
        scratchAt w h k+(augmentedAt q w h k-scratchAt w h k)≤z.val :=
      hz.imp id (fun h => (Nat.add_sub_of_le lo).trans_le ((Nat.le_add_right _ _).trans h))
    exact (out z hOut).trans (fr z hFr)

theorem compiled [DecidableEq F] (e : F ≃ Fin q) {xs : List ℕ}
    (M : Matrix (Fin h) (Fin xs.length) F) (hM : LinearIndependent F M.col)
    (W : s.reg 173=word b w) (T : s.reg 175=word b tape) (H : s.reg 176=word b h)
    (C : Counted s tape xs)
    (R : SelectLoop.Room b q xs.length (geo q w h xs.length) h)
    (hfit : augmentedAt q w h xs.length+xs.length*(2*xs.length)≤2^b)
    (input : SelectLoop.Read e s (geo q w h xs.length) M.row)
    (pc : (command e).span<2^b) :
    ∃ (t : State b) (cost : ℕ) (sel : Fin xs.length → Fin h),
      RAM.run (compile (command e)) (cost+1) (word b 0) s=some t ∧
      cost+1≤bound q h xs.length+1 ∧ Function.Injective sel ∧
      Augment.Tape t (outputAt w h xs.length) sel ∧
      GaussImage.Holds e t (augmentedAt q w h xs.length) (Augment.Selected M sel) 1 ∧
      Gauss.Good (Augment.Selected M sel) (Augment.Selected M sel) 1 0 ∧
      Pointers t q w h xs.length ∧ ROM e t w h xs.length ∧
      t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧ High s t ∧
      Frame s t (scratchAt w h xs.length)
        (augmentedAt q w h xs.length+xs.length*(2*xs.length)-scratchAt w h xs.length) := by
  obtain ⟨t,n,p,run,cost,inj,indices,aug,good,ptr,rom,h₀,h₁,high,frame⟩ :=
    exec e M hM W T H C R hfit input
  exact ⟨t,n,p,run.run_compile pc,by omega,inj,indices,aug,good,ptr,rom,h₀,h₁,high,frame⟩

end WMI.TensorPrune.AugmentBridge
