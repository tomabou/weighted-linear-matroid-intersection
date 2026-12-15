import WMI.TensorGatherBridge
import WMI.CostProfileResidualPlace

/-! Address construction for the actual skinny gather and minor selection,
from the charged residual placement and the memory-resident count. -/
namespace WMI.TensorPrune.GatherSetup
open WMI.RAM WMI.Packed.Walk WMI.Cost.ProfileDriver WMI.Cost.Merge
variable {b : ℕ} {s : State b}

def sourceAt (w k : ℕ) := w+2*k

def scratchAt (w h k : ℕ) := sourceAt w k+2*h*k

def pivotAt (w h k : ℕ) := scratchAt w h k+k

def indexAt (w h k : ℕ) := pivotAt w h k+h*k

def outputAt (w h k : ℕ) := indexAt w h k+h

def romAt (w h k : ℕ) := outputAt w h k+h

def geo (q w h k : ℕ) : WMI.TensorPrune.SelectLoop.Geometry where
  source := sourceAt w k
  scratch := scratchAt w h k
  pivots := pivotAt w h k
  indices := indexAt w h k
  out := outputAt w h k
  times := WMI.PivotCache.FieldInit.times q (romAt w h k)
  minus := romAt w h k+WMI.PivotCache.FieldInit.span q
  inv := WMI.PivotCache.FieldInit.inverse q (romAt w h k+WMI.PivotCache.FieldInit.span q)
  cap := h

def gatherPrep : List Op :=
  [.mov 206 174, .mov 208 173, .mov 215 175, .mov 216 173, .mov 242 234,
    .load 212 175, .alu .add 212 212 212, .alu .add 207 173 212,
    .alu .add 209 176 176,.mov 211 177]

theorem gather_prep {g : Layout} {q H i h src : ℕ} {xs : List ℕ}
    (A : Addresses s g q H i h src) (B : Header g s) (C : Counted s (g.out (2*i)) xs) :
    let u := execute gatherPrep s
    u.reg 206=word b src ∧ u.reg 207=word b (sourceAt (workAt g q H) xs.length) ∧
    u.reg 208=word b (workAt g q H) ∧ u.reg 209=word b (2*2^h) ∧
    u.reg 211=word b (rowWords g q) ∧ u.reg 215=word b (g.out (2*i)) ∧
    u.reg 216=word b (workAt g q H) ∧ u.reg 242=word b g.lanes ∧ u.mem=s.mem := by
  intro u
  have ht : s.mem (s.reg 175)=word b xs.length := by rw [A.leftTape]; exact C.1
  refine ⟨A.source,?_,A.work,?_,A.rowPitch,A.leftTape,A.work,B.lanes,rfl⟩
  · change Bin.eval .add (s.reg 173) (Bin.eval .add (s.mem (s.reg 175)) (s.mem (s.reg 175))) = _
    rw [A.work,ht,wAdd,wAdd,sourceAt,Nat.two_mul]
  · change Bin.eval .add (s.reg 176) (s.reg 176) = _
    rw [A.height,wAdd,Nat.two_mul]

theorem geometry_room {q w h k : ℕ} (hw : 1<2^b) (hq : q<2^b)
    (hh : h<2^b) (hk : k<2^b)
    (hf : romAt w h k+2*WMI.PivotCache.FieldInit.span q ≤2^b) :
    SelectLoop.Room b q k (geo q w h k) h := by
  constructor
  all_goals
    first
    | assumption
    | simp only [geo,sourceAt,scratchAt,pivotAt,indexAt,outputAt,romAt,
        WMI.PivotCache.FieldInit.times,WMI.PivotCache.FieldInit.inverse,
        WMI.PivotCache.FieldInit.span,Nat.mul_assoc] at *
      omega

def minorPrep (q : ℕ) : List Op :=
  [.load 215 175,.mov 216 176,.lit 217 0,.lit 202 0,.lit 203 1,.lit 176 q,
    .alu .add 218 215 215,.alu .add 210 173 218,
    .alu .mul 218 216 215,.alu .add 211 218 218,.alu .add 211 210 211,
    .alu .add 212 211 215,.alu .add 213 212 218,.alu .add 214 213 216,
    .alu .add 95 214 216,
    .lit 94 (q*q+q*q),.alu .add 174 95 94,
    .lit 94 (WMI.PivotCache.FieldInit.span q),.alu .add 175 95 94,
    .lit 94 (q*q+q*q+q*q),.alu .add 188 175 94]

theorem minor_prep {w h tape q : ℕ} {xs : List ℕ}
    (hW : s.reg 173=word b w) (hT : s.reg 175=word b tape)
    (hH : s.reg 176=word b h) (C : Counted s tape xs) :
    let u := execute (minorPrep q) s
    SelectLoop.Setup (q:=q) (d:=xs.length) u (geo q w h xs.length) 0 0 h ∧
      u.reg 95=word b (romAt w h xs.length) ∧ u.mem=s.mem := by
  let k := xs.length
  let u := execute (minorPrep q) s
  let vs := geo q w h k
  have ht : s.mem (s.reg 175)=word b k := hT ▸ C.1
  have h210 : u.reg 210=word b (sourceAt w k) := by
    change Bin.eval .add (s.reg 173) (Bin.eval .add (s.mem (s.reg 175)) (s.mem (s.reg 175)))=_
    rw [hW,ht,wAdd,wAdd,sourceAt,Nat.two_mul]
  have h218 : u.reg 218=word b (h*k) := by
    change Bin.eval .mul (s.reg 176) (s.mem (s.reg 175))=_
    rw [hH,ht,wMul]
  have h211 : u.reg 211=word b (scratchAt w h k) := by
    change Bin.eval .add (u.reg 210) (Bin.eval .add (u.reg 218) (u.reg 218))=_
    rw [h210,h218,wAdd,wAdd,scratchAt,Nat.mul_assoc,Nat.two_mul]
  have h212 : u.reg 212=word b (pivotAt w h k) := by
    change Bin.eval .add (u.reg 211) (s.mem (s.reg 175))=_
    rw [h211,ht,wAdd,pivotAt]
  have h213 : u.reg 213=word b (indexAt w h k) := by
    change Bin.eval .add (u.reg 212) (u.reg 218)=_
    rw [h212,h218,wAdd,indexAt]
  have h214 : u.reg 214=word b (outputAt w h k) := by
    change Bin.eval .add (u.reg 213) (s.reg 176)=_
    rw [h213,hH,wAdd,outputAt]
  have h95 : u.reg 95=word b (romAt w h k) := by
    change Bin.eval .add (u.reg 214) (s.reg 176)=_
    rw [h214,hH,wAdd,romAt]
  have h174 : u.reg 174=word b vs.times := by
    change Bin.eval .add (u.reg 95) (word b (q*q+q*q))=_
    rw [h95,wAdd]
    rfl
  have h175 : u.reg 175=word b vs.minus := by
    change Bin.eval .add (u.reg 95) (word b (WMI.PivotCache.FieldInit.span q))=_
    rw [h95,wAdd]
    rfl
  have h188 : u.reg 188=word b vs.inv := by
    change Bin.eval .add (u.reg 175) (word b (q*q+q*q+q*q))=_
    rw [h175,wAdd]
    rfl
  exact ⟨⟨by simpa [vs,geo] using h210,h211,h212,h213,h214,ht,hH,rfl,rfl,rfl,
    h174,h175,rfl,h188⟩,h95,rfl⟩

open WMI.PivotCache.FieldInit (code install span times minus inverse)
open WMI.PivotCache.Word (Table)
open WMI.PivotCache.Append (Inverses)
open WMI.Packed

def romCode {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) : Cmd :=
  .seq (code e) (.seq (.op (.mov 95 175)) (code e))

theorem field_saves {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) {z : Reg}
    (hz : z.val<96 ∨ 97<z.val) : Rows.saves z (code e) = true := by
  have hn (r : Reg) (h : r.val=96 ∨ r.val=97) : z≠r := by
    intro eq
    rw [eq] at hz
    omega
  have hs : ∀ xs, Rows.saves z (block (WMI.PivotCache.FieldInit.emit xs)) = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change Rows.saves z (block (WMI.PivotCache.FieldInit.cell x ++
        WMI.PivotCache.FieldInit.emit xs)) = true
      simp [WMI.PivotCache.FieldInit.cell,block,Rows.saves,Rows.silent,ih,
        hn 96 (by decide),hn 97 (by decide)]
  exact hs _

theorem rom_saves {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) {z : Reg}
    (hz : z.val<95 ∨ 97<z.val) : Rows.saves z (romCode e)=true := by
  have hi := field_saves e (by omega : z.val<96 ∨ 97<z.val)
  have hn : z≠95 := by
    intro eq
    rw [eq] at hz
    have : (95 : Reg).val=95 := rfl
    omega
  simp [romCode,Rows.saves,Rows.silent,hi,hn]

theorem rom_exec {F : Type} [Field F] {q p : ℕ} (e : F ≃ Fin q)
    (hP : s.reg 95=word b p) (hP' : s.reg 175=word b (p+span q))
    (fit : p+2*span q≤2^b) :
    ∃ t, Exec (romCode e) s (8*span q+1) t ∧
      Table e (·*·) t (times q p) ∧ Table e (·-·) t (p+span q) ∧
      Inverses e t (inverse q (p+span q)) ∧ Frame s t p (2*span q) := by
  let u := execute (WMI.PivotCache.FieldInit.emit (WMI.PivotCache.FieldInit.init e)) s
  obtain ⟨hU,_,_,hMul,_,_,hUFrame⟩ := install e hP (by omega)
  change Exec (code e) s (4*span q) u at hU
  let v := (Op.mov 95 175).exec u
  have hp : v.reg 95=word b (p+span q) :=
    (Rows.saved hU 175 (field_saves e (by decide))).trans hP'
  let t := execute (WMI.PivotCache.FieldInit.emit (WMI.PivotCache.FieldInit.init e)) v
  obtain ⟨hV,_,_,_,hSub,hInv,hVFrame⟩ := install e hp (by omega)
  change Exec (code e) v (4*span q) t at hV
  refine ⟨t,?_,?_,hSub,hInv,?_⟩
  · have trail : Exec (romCode e) s (4*span q+(1+4*span q)) t :=
      .seq hU (.seq .op hV)
    rwa [show 4*span q+(1+4*span q)=8*span q+1 by omega] at trail
  · exact ElimRAM.preserves_table e (·*·)
      (by unfold times span at *; omega) (by unfold times span; omega)
      hVFrame hMul
  · intro a ha
    exact (hVFrame a (by omega)).trans (hUFrame a (by omega))

def anchor : List Op := [.mov 250 171,.mov 251 172]
def returnAnchors : List Op := [.mov 171 250,.mov 172 251]

def minorCode {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) : Cmd :=
  .seq (block (anchor++minorPrep q))
    (.seq (romCode e) (.seq (SelectLoop.command e) (block returnAnchors)))

theorem minor_saves {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) {z : Reg}
    (hz : 218<z.val) : Rows.saves z (SelectLoop.command e) = true := by
  have hn (x : Reg) (hx : x.val≤218) : z≠x := by
    intro eq
    rw [eq] at hz
    omega
  have hs := SelectLoop.stable_body e z (by omega : 187<z.val) (hn 202 (by decide))
  simp [SelectLoop.command,SelectLoop.body,SelectLoop.head,SelectLoop.bump,block,
    Rows.saves,Rows.silent,hs,hn 155 (by decide),hn 156 (by decide),hn 157 (by decide),
    hn 158 (by decide),hn 181 (by decide),hn 182 (by decide),hn 183 (by decide),
    hn 184 (by decide),hn 185 (by decide),hn 186 (by decide),hn 200 (by decide),
    hn 201 (by decide),hn 210 (by decide),hn 216 (by decide),hn 217 (by decide)]

theorem run_minor {F : Type} [Field F] [DecidableEq F] {q w h tape : ℕ}
    (e : F ≃ Fin q) {xs : List ℕ} (M : Matrix (Fin h) (Fin xs.length) F)
    (hM : LinearIndependent F M.col) (hW : s.reg 173=word b w)
    (hT : s.reg 175=word b tape) (hH : s.reg 176=word b h) (C : Counted s tape xs)
    (R : SelectLoop.Room b q xs.length (geo q w h xs.length) h)
    (hR : romAt w h xs.length+2*span q≤2^b)
    (input : SelectLoop.Read e s (geo q w h xs.length) M.row) :
    ∃ (t : State b) (k : ℕ) (p : Fin xs.length → Fin h),
      Exec (minorCode e) s k t ∧
      k≤SelectLoop.ticks xs.length h h+8*span q+26 ∧ Function.Injective p ∧
      (∀ j : Fin xs.length, t.mem (word b ((geo q w h xs.length).out+j.val))=word b (p j).val) ∧
      (M.submatrix p id).det ≠ 0 ∧ t.reg 202=word b xs.length ∧
      t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧
      (∀ z : Reg, 220≤z.val → z.val≤237 → t.reg z=s.reg z) ∧
      Frame s t (scratchAt w h xs.length)
        (romAt w h xs.length+2*span q-scratchAt w h xs.length) := by
  let a := execute anchor s
  let u := execute (minorPrep q) a
  let g := geo q w h xs.length
  have C' : Counted a tape xs := by
    have go {ys : List ℕ} {p : ℕ} (hx : Tape s p ys) : Tape a p ys := by
      induction ys generalizing p with
      | nil => trivial
      | cons _ _ ih => exact ⟨hx.1,ih hx.2⟩
    exact ⟨C.1,go C.2⟩
  obtain ⟨hA,h95,hmem⟩ := minor_prep (s:=a) (show a.reg 173=_ from hW)
    (show a.reg 175=_ from hT) (show a.reg 176=_ from hH) C'
  change SelectLoop.Setup (q:=q) (d:=xs.length) u g 0 0 h at hA
  obtain ⟨v,hv,hm,hs,hi,hvf⟩ := rom_exec e h95 hA.sub hR
  have stable (z : Reg) (hz : 97<z.val) : v.reg z=u.reg z :=
    Rows.saved hv z (rom_saves e (.inr hz))
  have hVA : SelectLoop.Setup (q:=q) (d:=xs.length) v g 0 0 h := by
    constructor <;> first
    | exact (stable _ (by decide)).trans hA.srcPtr
    | exact (stable _ (by decide)).trans hA.candidate
    | exact (stable _ (by decide)).trans hA.history
    | exact (stable _ (by decide)).trans hA.indices
    | exact (stable _ (by decide)).trans hA.chosen
    | exact (stable _ (by decide)).trans hA.width
    | exact (stable _ (by decide)).trans hA.left
    | exact (stable _ (by decide)).trans hA.index
    | exact (stable _ (by decide)).trans hA.one
    | exact (stable _ (by decide)).trans hA.mul
    | exact (stable _ (by decide)).trans hA.sub
    | exact (stable _ (by decide)).trans hA.inv
    | exact (stable _ (by decide)).trans hA.alphabet
  have room : h ≤ g.cap := Nat.le_refl _
  have hiV : SelectLoop.Read e v g M.row := by
    intro r
    apply ElimRAM.cells_frame e _ (input r)
    intro j hj
    have ha := R.a₀
    have hb := R.a₁
    have hc := R.a₂
    have hd := R.a₃
    have Mul := Nat.mul_le_mul_right xs.length (show r.val+1≤h from r.isLt)
    rw [Nat.succ_mul] at Mul
    rw [List.length_ofFn] at hj
    have hl : g.source+r.val*xs.length+j<romAt w h xs.length := by
      change sourceAt w xs.length+r.val*xs.length+j<romAt w h xs.length
      change sourceAt w xs.length+h*xs.length≤scratchAt w h xs.length at ha
      unfold romAt outputAt indexAt pivotAt
      omega
    have hu : u.mem=s.mem := hmem.trans rfl
    rw [hvf _ (.inl (by rw [word_exact (hl.trans_le (by omega))]; exact hl)),hu]
  obtain ⟨z,k,hp,he,hk,hf,hinj,hbuf,hcount,hdet⟩ := SelectLoop.minor_exec e M hM hVA R room hm hs hi hiV
  change k≤SelectLoop.ticks xs.length h h at hk
  let t := execute returnAnchors z
  have hmem' : t.mem=z.mem := rfl
  have saved (i : Reg) (hi : (218 : ℕ) < i.val) : z.reg i=v.reg i :=
    Rows.saved he i (minor_saves e hi)
  have savedU (i : Reg) (hi : (218 : ℕ) < i.val) : z.reg i=u.reg i :=
    (saved i hi).trans (stable i (by omega))
  refine ⟨t,23+(8*span q+1+(k+2)),hp,?_,?_,hinj,?_,hdet,hcount,?_,?_,?_,?_⟩
  · have hInit : Exec (block (anchor++minorPrep q)) s (anchor++minorPrep q).length u := by
      rw [show u=execute (anchor++minorPrep q) s by simp [u,a,execute_append]]
      exact block_exec _ _
    exact .seq hInit (.seq hv (.seq he (block_exec _ _)))
  · have : (anchor++minorPrep q).length=23 := rfl
    have : returnAnchors.length=2 := rfl
    omega
  · intro j
    rw [hmem']
    exact hbuf j
  · exact savedU 250 (by decide)
  · exact savedU 251 (by decide)
  · intro i h₁ h₂
    have hne (a : Reg) (ha : a.val<220 ∨ 237<a.val) : i≠a := by intro eq; rw [eq] at h₁ h₂; omega
    have hU : u.reg i=s.reg i := by
      simp [u,a,minorPrep,anchor,Op.exec,State.put,
        hne 188 (by decide),hne 94 (by decide),hne 175 (by decide),hne 174 (by decide),
        hne 95 (by decide),hne 214 (by decide),hne 213 (by decide),hne 212 (by decide),
        hne 211 (by decide),hne 218 (by decide),hne 210 (by decide),hne 176 (by decide),
        hne 203 (by decide),hne 202 (by decide),hne 217 (by decide),hne 216 (by decide),
        hne 215 (by decide),hne 251 (by decide),hne 250 (by decide)]
    rw [show t.reg i=z.reg i by simp [t,returnAnchors,Op.exec,State.put,
      hne 171 (by decide),hne 172 (by decide)],savedU i (by omega),hU]
  · intro addr ha
    have hr := R.a₀
    have hclose : g.out+g.cap=romAt w h xs.length := rfl
    have hsc : g.scratch=scratchAt w h xs.length := rfl
    have hr' : scratchAt w h xs.length≤romAt w h xs.length := by
      unfold romAt outputAt indexAt pivotAt
      omega
    rw [hmem',hf addr (by rw [hsc,hclose]; omega),hvf addr (by omega),hmem]
    rfl

end WMI.TensorPrune.GatherSetup
