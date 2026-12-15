import WMI.PivotTwinDualCold
import WMI.TwinDualPlace

/-! Runtime construction of the immutable key directory and both reverse
geometry records. The column position permutations and primal dictionary
data are not moved or rewritten by this command. -/
namespace WMI.PivotCache.TwinDual.Cold.Meta
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b}

def dims (q : ℕ) : List Op :=
  [.lit 72 1,.lit 73 q,.lit 70 0,.load 71 70,.load 70 72,
    .alu .add 70 70 71,.alu .add 70 70 71,
    .alu .add 74 71 247,.alu .sub 74 74 72,.alu .shr 74 74 246,
    .alu .add 75 70 247,.alu .sub 75 75 72,.alu .shr 75 75 246,
    .alu .mul 76 74 73,.alu .mul 77 75 247,.alu .add 77 77 72,
    .alu .mul 77 77 76,.alu .add 77 77 73,
    .alu .add 78 71 72,.alu .mul 78 78 76]

def low : List Op :=
  [.mov 79 90,.lit 80 4,.alu .add 80 79 80,.alu .add 81 80 70,
    .lit 82 25,.alu .add 82 81 82,.alu .add 83 82 70]

def rawInto (d : ℕ) (dest : Reg) := AspectGate.power d ++ [.lit dest 13,.alu .add dest 185 dest]

def high (d : ℕ) : List Op := AspectGate.power d ++
  [.mov 95 185,.alu .add 94 95 95,.alu .add 96 95 71,.alu .add 97 96 78,.alu .add 98 97 77,
    .alu .add 99 94 71,.alu .add 105 99 78,.alu .add 106 105 77]

def calcOps (q g h d : ℕ) := Bank.position 8 ++ dims q ++ low ++ rawInto g 84 ++ rawInto h 86 ++ high d

def keyRegs : List Reg := [80,81,82,83]
def leftRegs : List Reg := [84,95,96,76,71,247,97,98,246]
def rightRegs : List Reg := [86,94,99,76,71,247,105,106,246]

def dumpAt (src : Reg) (skip : ℕ) (rs : List Reg) : List Op :=
  [.lit 89 1,.lit 90 skip,.alu .add 90 src 90] ++ Bank.dump rs

def writeOps := dumpAt 79 0 keyRegs ++ dumpAt 81 16 leftRegs ++ dumpAt 83 16 rightRegs

def code (q g h d : ℕ) := Cmd.seq (block (calcOps q g h d)) (block writeOps)

def ticks (g h d : ℕ) := g+h+d+109

private theorem parts_word (a : ℕ) (hB : 2^H≤b) (fit : a+2^H<2^b) :
    Bin.eval .shr (Bin.eval .sub (Bin.eval .add (word b a) (word b (2^H))) (word b 1)) (word b H)
      =word b (Rows.parts a (2^H)) := by
  have hz := (Nat.lt_two_pow_self (n:=H)).trans_le hB
  have hm : 1≤a+2^H := (Nat.two_pow_pos H).trans_le (Nat.le_add_left _ _)
  rw [wAdd,wSub fit hm]
  change (if (word b H).val < b then word b ((word b (a+2^H-1)).val >>> (word b H).val)
    else word b 0)=_
  rw [word_exact (hz.trans Nat.lt_two_pow_self),word_exact (by omega),ite_eq_left hz,Nat.shiftRight_eq_div_pow]
  rfl

private theorem dims_exec (hc : Bank.Header s n) (hr : s.mem (word b 0)=word b r)
    (hl : s.reg 247=word b (2^H)) (hd : s.reg 246=word b H) (hB : 2^H≤b)
    (fr : r+2^H<2^b) (fn : cols r n+2^H<2^b) :
    let t := execute (dims q) s
    t.mem=s.mem ∧ t.reg 90=s.reg 90 ∧ t.reg 203=s.reg 203 ∧
    t.reg 70=word b (cols r n) ∧ t.reg 71=word b r ∧ t.reg 76=word b (Rows.stride r q (2^H)) ∧
    t.reg 77=word b ((Rows.parts (cols r n) (2^H)*2^H+1)*Rows.stride r q (2^H)+q) ∧
    t.reg 78=word b ((r+1)*Rows.stride r q (2^H)) ∧ t.reg 247=word b (2^H) ∧ t.reg 246=word b H := by
  intro t
  have wn : s.mem (word b 1)=word b n := hc
  have h₀ : t.reg 70=word b (cols r n) := by
    change Bin.eval .add (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0))) (s.mem (word b 0))=_
    rw [wn,hr,wAdd,wAdd]
    congr 1
    unfold cols
    omega
  have hr₀ : t.reg 71=word b r := hr
  have P₀ : Bin.eval .shr (Bin.eval .sub (Bin.eval .add (s.mem (word b 0)) (s.reg 247))
      (word b 1)) (s.reg 246)=word b (Rows.parts r (2^H)) := by
    rw [hr,hl,hd,parts_word _ hB fr]
  have P₁ : Bin.eval .shr (Bin.eval .sub (Bin.eval .add (t.reg 70) (s.reg 247))
      (word b 1)) (s.reg 246)=word b (Rows.parts (cols r n) (2^H)) := by
    rw [h₀,hl,hd,parts_word _ hB fn]
  have str : t.reg 76=word b (Rows.stride r q (2^H)) := by
    change Bin.eval .mul (Bin.eval .shr (Bin.eval .sub (Bin.eval .add (s.mem (word b 0)) (s.reg 247))
      (word b 1)) (s.reg 246)) (word b q)=_
    rw [P₀,wMul]
    rfl
  refine ⟨rfl,rfl,rfl,h₀,hr₀,str,?_,?_,hl,hd⟩
  · change Bin.eval .add (Bin.eval .mul (Bin.eval .add (Bin.eval .mul
      (Bin.eval .shr (Bin.eval .sub (Bin.eval .add (t.reg 70) (s.reg 247)) (word b 1)) (s.reg 246))
      (s.reg 247)) (word b 1)) (t.reg 76)) (word b q)=_
    rw [P₁,hl,str,wMul,wAdd,wMul,wAdd]
  · change Bin.eval .mul (Bin.eval .add (t.reg 71) (word b 1)) (t.reg 76)=_
    rw [hr₀,str,wAdd,wMul]

private theorem raw_into (p : ℕ) (a : Reg) (ha : a≠185)
    (v : s.reg 203=word b (n+2)) :
    let t := execute (rawInto p a) s
    t.reg a=word b (Bank.raw p n) ∧ t.mem=s.mem ∧
      ∀ z : Reg, z≠a → z≠185 → t.reg z=s.reg z := by
  simp only [rawInto,execute_append]
  let u := execute (AspectGate.power p) s
  have E := AspectGate.power_exact p v
  refine ⟨?_,AspectGate.power_mem p,?_⟩
  · change ((u.put a (word b 13)).put a _).reg a=_
    rw [State.put_eq]
    change Bin.eval .add ((u.put a (word b 13)).reg 185) ((u.put a (word b 13)).reg a)=_
    rw [State.put_eq]
    rw [State.put_ne _ _ (Ne.symm ha),E,wAdd]
    rfl
  · intro z az za
    change ((u.put a (word b 13)).put a _).reg z=s.reg z
    rw [State.put_ne _ _ az,State.put_ne _ _ az,AspectGate.power_frame _ za]

structure Prepared (P : Engines e η g h) (s : State b) (r n H : ℕ) : Prop where
  keys : s.reg 79=word b (PlaceFixed.lowKeys n)
  mapL : s.reg 80=word b (PlaceFixed.lowMap r n false)
  headL : s.reg 81=word b (PlaceFixed.lowHeader r n false)
  mapR : s.reg 82=word b (PlaceFixed.lowMap r n true)
  headR : s.reg 83=word b (PlaceFixed.lowHeader r n true)
  rawL : s.reg 84=word b (Bank.raw g n)
  rawR : s.reg 86=word b (Bank.raw h n)
  scanL : s.reg 95=word b (PlaceFixed.reverseScan (PlaceFixed.X P n) false)
  scanR : s.reg 94=word b (PlaceFixed.reverseScan (PlaceFixed.X P n) true)
  uL : s.reg 96=word b (PlaceFixed.reverseScan (PlaceFixed.X P n) false+r)
  uR : s.reg 99=word b (PlaceFixed.reverseScan (PlaceFixed.X P n) true+r)
  stride : s.reg 76=word b (Rows.stride r q (2^H))
  rank : s.reg 71=word b r
  lanes : s.reg 247=word b (2^H)
  depth : s.reg 246=word b H
  baseL : s.reg 97=word b ((PlaceFixed.site P r n H
    (fun _ => Equiv.refl (Fin (cols r n))) false).base)
  baseR : s.reg 105=word b ((PlaceFixed.site P r n H
    (fun _ => Equiv.refl (Fin (cols r n))) true).base)
  workL : s.reg 98=word b ((PlaceFixed.site P r n H
    (fun _ => Equiv.refl (Fin (cols r n))) false).tile)
  workR : s.reg 106=word b ((PlaceFixed.site P r n H
    (fun _ => Equiv.refl (Fin (cols r n))) true).tile)

private theorem calc_exec (hc : Bank.Header s n) (hr : s.mem (word b 0)=word b r)
    (hl : s.reg 247=word b (2^H)) (hd : s.reg 246=word b H) (hB : 2^H≤b)
    (fr : r+2^H<2^b) (fn : cols r n+2^H<2^b) :
    let t := execute (calcOps q g h (PlaceFixed.edge P)) s
    Prepared P t r n H ∧ t.mem=s.mem := by
  obtain ⟨atA,ma,ra⟩ := Bank.position_exec 8 hc
  let a := execute (Bank.position 8) s
  have ca : Bank.Header a n := (congrFun ma _).trans hc
  have hrA := (congrFun ma _).trans hr
  have la := (ra 247 (by decide) (by decide) (by decide) (by decide)).trans hl
  have da := (ra 246 (by decide) (by decide) (by decide) (by decide)).trans hd
  let v := execute (dims q) a
  obtain ⟨mv,r90,r203,c70,c71,c76,c77,c78,c247,c246⟩ := dims_exec (q:=q) ca hrA la da hB fr fn
  have gas : a.reg 203=word b (n+2) := by
    simp only [a,Bank.position,execute_append]
    change (execute (AspectGate.power 8) (execute Bank.move s)).reg 203=_
    rw [AspectGate.power_frame _ (by decide)]
    change Bin.eval .add (s.mem (word b 1)) (word b 2)=_
    rw [show s.mem (word b 1)=_ from hc,wAdd]
  let w := execute low v
  have KW : w.reg 79=word b (PlaceFixed.lowKeys n) := r90.trans atA.2
  have ML : w.reg 80=word b (PlaceFixed.lowMap r n false) := by
    change Bin.eval .add (w.reg 79) (word b 4)=_
    rw [KW,wAdd]
    rfl
  have HL : w.reg 81=word b (PlaceFixed.lowHeader r n false) := by
    change Bin.eval .add (w.reg 80) (v.reg 70)=_
    rw [ML,c70,wAdd]
    rfl
  have MR : w.reg 82=word b (PlaceFixed.lowMap r n true) := by
    change Bin.eval .add (w.reg 81) (word b 25)=_
    rw [HL,wAdd]
    unfold PlaceFixed.lowHeader PlaceFixed.lowMap
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero,ite_true]
    congr 1
  have HR : w.reg 83=word b (PlaceFixed.lowHeader r n true) := by
    change Bin.eval .add (w.reg 82) (v.reg 70)=_
    rw [MR,c70,wAdd]
    rfl
  let left := execute (rawInto g 84) w
  have wd : w.reg 203=word b (n+2) := r203.trans gas
  obtain ⟨u₀,ml,rl⟩ := raw_into g 84 (by decide) wd
  let right := execute (rawInto h 86) left
  obtain ⟨u₁,mr,rr⟩ := raw_into h 86 (by decide) ((rl 203 (by decide) (by decide)).trans wd)
  let top := execute (AspectGate.power (PlaceFixed.edge P)) right
  have hi : top.reg 185=word b (PlaceFixed.X P n) := AspectGate.power_exact _ 
    ((rr 203 (by decide) (by decide)).trans ((rl 203 (by decide) (by decide)).trans wd))
  let endOps : List Op :=
    [.mov 95 185,.alu .add 94 95 95,.alu .add 96 95 71,.alu .add 97 96 78,.alu .add 98 97 77,
      .alu .add 99 94 71,.alu .add 105 99 78,.alu .add 106 105 77]
  let y := execute endOps top
  have same (z : Reg) (h₀ : z≠84) (h₁ : z≠86) (h₂ : z≠185) :
      top.reg z=w.reg z := (AspectGate.power_frame _ h₂).trans ((rr z h₁ h₂).trans (rl z h₀ h₂))
  have nn : top.reg 71=word b r := (same 71 (by decide) (by decide) (by decide)).trans c71
  have es : top.reg 78=word b ((r+1)*Rows.stride r q (2^H)) := (same 78 (by decide) (by decide) (by decide)).trans c78
  have ef : top.reg 77=word b ((Rows.parts (cols r n) (2^H)*2^H+1)*Rows.stride r q (2^H)+q) :=
    (same 77 (by decide) (by decide) (by decide)).trans c77
  have l95 : y.reg 95=word b (PlaceFixed.reverseScan (PlaceFixed.X P n) false) := hi
  have r94 : y.reg 94=word b (PlaceFixed.reverseScan (PlaceFixed.X P n) true) := by
    change Bin.eval .add (y.reg 95) (y.reg 95)=_
    rw [l95,wAdd]
    unfold PlaceFixed.reverseScan
    simp
    congr 1
    omega
  have l96 : y.reg 96=word b (PlaceFixed.reverseScan (PlaceFixed.X P n) false+r) := by
    change Bin.eval .add (y.reg 95) (top.reg 71)=_
    rw [l95,nn,wAdd]
  have r99 : y.reg 99=word b (PlaceFixed.reverseScan (PlaceFixed.X P n) true+r) := by
    change Bin.eval .add (y.reg 94) (top.reg 71)=_
    rw [r94,nn,wAdd]
  have l97 : y.reg 97=word b ((PlaceFixed.site P r n H (fun _ => Equiv.refl _) false).base) := by
    change Bin.eval .add (y.reg 96) (top.reg 78)=_
    rw [l96,es,wAdd]
    rfl
  have r105 : y.reg 105=word b ((PlaceFixed.site P r n H (fun _ => Equiv.refl _) true).base) := by
    change Bin.eval .add (y.reg 99) (top.reg 78)=_
    rw [r99,es,wAdd]
    rfl
  have l98 : y.reg 98=word b ((PlaceFixed.site P r n H (fun _ => Equiv.refl _) false).tile) := by
    change Bin.eval .add (y.reg 97) (top.reg 77)=_
    rw [l97,ef,wAdd]
    simp only [PlaceFixed.site,Planes.endDst,Rect.endOf,Rows.stride]
    congr 1
    ring
  have r106 : y.reg 106=word b ((PlaceFixed.site P r n H (fun _ => Equiv.refl _) true).tile) := by
    change Bin.eval .add (y.reg 105) (top.reg 77)=_
    rw [r105,ef,wAdd]
    simp only [PlaceFixed.site,Planes.endDst,Rect.endOf,Rows.stride]
    congr 1
    ring
  have eq : execute (calcOps q g h (PlaceFixed.edge P)) s=y := by
    simp only [calcOps,high,execute_append]
    rfl
  rw [eq]
  refine ⟨⟨(same 79 (by decide) (by decide) (by decide)).trans KW,
    (same 80 (by decide) (by decide) (by decide)).trans ML,
    (same 81 (by decide) (by decide) (by decide)).trans HL,
    (same 82 (by decide) (by decide) (by decide)).trans MR,
    (same 83 (by decide) (by decide) (by decide)).trans HR,
    (AspectGate.power_frame _ (by decide)).trans ((rr 84 (by decide) (by decide)).trans u₀),
    (AspectGate.power_frame _ (by decide)).trans u₁,
    l95,r94,l96,r99,(same 76 (by decide) (by decide) (by decide)).trans c76,nn,
    (same 247 (by decide) (by decide) (by decide)).trans c247,
    (same 246 (by decide) (by decide) (by decide)).trans c246,l97,r105,l98,r106⟩,?_⟩
  exact (AspectGate.power_mem _).trans (mr.trans (ml.trans (mv.trans ma)))

private theorem dump_keep (rs : List Reg) (z : Reg) (hz : z≠90) :
    (execute (Bank.dump rs) s).reg z=s.reg z := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [Bank.dump,execute_cons,execute_cons,ih]
    exact State.put_ne _ _ hz

private theorem dump_at {a : ℕ} (src : Reg) (off : ℕ) (rs : List Reg)
    (srcOK : src≠89 ∧ src≠90) (S : Bank.Safe rs) (rd : s.reg src=word b a)
    (fit : a+off+rs.length≤2^b) :
    Bank.Archive s (execute (dumpAt src off rs) s) (a+off) rs ∧
      Load.Outside s (execute (dumpAt src off rs) s) (a+off) rs.length ∧
      ∀ z : Reg, z≠89 → z≠90 → (execute (dumpAt src off rs) s).reg z=s.reg z := by
  let head := execute [.lit 89 1,.lit 90 off,.alu .add 90 src 90] s
  have hs : head.reg 90=word b (a+off) := by
    change Bin.eval .add (((s.put 89 (word b 1)).put 90 (word b off)).reg src) (word b off)=_
    rw [State.put_ne _ _ srcOK.2,State.put_ne _ _ srcOK.1,rd,wAdd]
  have keep (z : Reg) (h₁ : z≠89) (h₂ : z≠90) : head.reg z=s.reg z := by
    exact (State.put_ne _ _ h₂).trans ((State.put_ne _ _ h₂).trans (State.put_ne _ _ h₁))
  obtain ⟨arc,fr⟩ := Bank.dump_exec rs S (show Bank.At head (a+off) from ⟨rfl,hs⟩) fit
    (fun z h => keep z (S _ h).1 (S _ h).2)
  simp only [dumpAt,execute_append]
  exact ⟨arc,fr,fun z h₁ h₂ => (dump_keep rs z h₂).trans (keep z h₁ h₂)⟩

def Ready (_P : Engines e η g h) (Z : Layout r n) (s : State b) (H : ℕ) :=
  metaImage Z s ∧ ∀ x,
    ReverseMove.Header s (Z.data x).headerAddr (Bank.raw (side g h x) n)
      (Z.data x).scan (Z.data x).u r q (2^H) ∧
    ReverseEager.Meta s (Z.data x).headerAddr (Z.data x).base (Z.data x).tile H

def Frame (Z : Layout r n) (s t : State b) :=
  ∀ a : Word b, Off Z.keys (Z.keys+4) a.val →
    Off ((Z.data false).headerAddr+16) ((Z.data false).headerAddr+25) a.val →
    Off ((Z.data true).headerAddr+16) ((Z.data true).headerAddr+25) a.val →
    t.mem a=s.mem a

private theorem write_exec
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n))
    (A : Prepared P s r n H) (R : Room P (PlaceFixed.layout P r n H perm) H b) :
    let t := execute writeOps s
    Ready P (PlaceFixed.layout P r n H perm) t H ∧ Frame (PlaceFixed.layout P r n H perm) s t := by
  let Z := PlaceFixed.layout P r n H perm
  let v := execute (dumpAt 79 0 keyRegs) s
  let w := execute (dumpAt 81 16 leftRegs) v
  let t := execute (dumpAt 83 16 rightRegs) w
  have lim : start g h n false≤2^b := ((R.bankOrder false).trans (R.bankStop false)).trans R.fit
  have fK : Z.keys+4≤2^b := R.keyhigh.trans lim
  have fL : (Z.data false).headerAddr+25≤2^b := (R.metaHi false).trans lim
  have fR : (Z.data true).headerAddr+25≤2^b := (R.metaHi true).trans lim
  have order₀ : Z.keys+4≤(Z.data false).headerAddr+16 := by
    change PlaceFixed.lowKeys n+4≤PlaceFixed.lowHeader r n false+16
    unfold PlaceFixed.lowHeader PlaceFixed.lowMap
    simp
    omega
  have order₁ : (Z.data false).headerAddr+25≤(Z.data true).headerAddr+16 := by
    change PlaceFixed.lowHeader r n false+25≤PlaceFixed.lowHeader r n true+16
    unfold PlaceFixed.lowHeader PlaceFixed.lowMap
    simp
    omega
  obtain ⟨vk,vL,vS⟩ := dump_at (a:=Z.keys) 79 0 keyRegs (by decide) (by unfold Bank.Safe keyRegs;decide)
    A.keys (by simpa [keyRegs] using fK)
  have HL : v.reg 81=word b ((Z.data false).headerAddr) := (vS _ (by decide) (by decide)).trans A.headL
  obtain ⟨wl,wL,wS⟩ := dump_at 81 16 leftRegs (by decide) (by unfold Bank.Safe leftRegs;decide)
    HL (by simpa [leftRegs] using fL)
  have HR : w.reg 83=word b ((Z.data true).headerAddr) :=
    (wS _ (by decide) (by decide)).trans ((vS _ (by decide) (by decide)).trans A.headR)
  obtain ⟨tr,tL,_⟩ := dump_at 83 16 rightRegs (by decide) (by unfold Bank.Safe rightRegs;decide)
    HR (by simpa [rightRegs] using fR)
  have kkW : Bank.Archive s w Z.keys keyRegs := (show Bank.Archive s v Z.keys keyRegs by simpa using vk).frame
    fK (fun a _ hi => wL a (Or.inl (hi.trans_le order₀)))
  have kkT := kkW.frame (t:=t) fK (fun a _ hi => tL a (Or.inl (hi.trans_le (order₀.trans (by omega)))))
  have llT := wl.frame (t:=t) fL (fun a _ hi => tL a (Or.inl (hi.trans_le order₁)))
  have keepL (z : Reg) (h₁ : z≠89) (h₂ : z≠90) : v.reg z=s.reg z := vS _ h₁ h₂
  have keepR (z : Reg) (h₁ : z≠89) (h₂ : z≠90) : w.reg z=s.reg z := (wS _ h₁ h₂).trans (vS _ h₁ h₂)
  change Ready P Z t H ∧ Frame Z s t
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    cases x
    · exact ⟨kkT.1.trans A.mapL,kkT.2.1.trans A.headL⟩
    · exact ⟨kkT.2.2.1.trans A.mapR,kkT.2.2.2.1.trans A.headR⟩
  · intro x
    cases x
    · refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
      · exact llT.1.trans ((keepL _ (by decide) (by decide)).trans A.rawL)
      · exact llT.2.1.trans ((keepL _ (by decide) (by decide)).trans A.scanL)
      · exact llT.2.2.1.trans ((keepL _ (by decide) (by decide)).trans A.uL)
      · exact llT.2.2.2.1.trans ((keepL _ (by decide) (by decide)).trans A.stride)
      · exact llT.2.2.2.2.1.trans ((keepL _ (by decide) (by decide)).trans A.rank)
      · exact llT.2.2.2.2.2.1.trans ((keepL _ (by decide) (by decide)).trans A.lanes)
      · exact llT.2.2.2.2.2.2.1.trans ((keepL _ (by decide) (by decide)).trans A.baseL)
      · exact llT.2.2.2.2.2.2.2.1.trans ((keepL _ (by decide) (by decide)).trans A.workL)
      · exact llT.2.2.2.2.2.2.2.2.1.trans ((keepL _ (by decide) (by decide)).trans A.depth)
    · refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
      · exact tr.1.trans ((keepR _ (by decide) (by decide)).trans A.rawR)
      · exact tr.2.1.trans ((keepR _ (by decide) (by decide)).trans A.scanR)
      · exact tr.2.2.1.trans ((keepR _ (by decide) (by decide)).trans A.uR)
      · exact tr.2.2.2.1.trans ((keepR _ (by decide) (by decide)).trans A.stride)
      · exact tr.2.2.2.2.1.trans ((keepR _ (by decide) (by decide)).trans A.rank)
      · exact tr.2.2.2.2.2.1.trans ((keepR _ (by decide) (by decide)).trans A.lanes)
      · exact tr.2.2.2.2.2.2.1.trans ((keepR _ (by decide) (by decide)).trans A.baseR)
      · exact tr.2.2.2.2.2.2.2.1.trans ((keepR _ (by decide) (by decide)).trans A.workR)
      · exact tr.2.2.2.2.2.2.2.2.1.trans ((keepR _ (by decide) (by decide)).trans A.depth)
  · intro a hK hL hR
    exact (tL a hR).trans ((wL a hL).trans (vL a hK))

theorem exec {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} (R : Room P (PlaceFixed.layout P r n H perm) H b)
    (hc : Bank.Header s n) (hr : s.mem (word b 0)=word b r)
    (hl : s.reg 247=word b (2^H)) (hd : s.reg 246=word b H)
    (text : (code q g h (PlaceFixed.edge P)).span<2^b) :
    ∃ t, Exec (code q g h (PlaceFixed.edge P)) s (ticks g h (PlaceFixed.edge P)) t ∧
      RAM.run (compile (code q g h (PlaceFixed.edge P))) (ticks g h (PlaceFixed.edge P)+1)
        (word b 0) s=some t ∧
      Ready P (PlaceFixed.layout P r n H perm) t H ∧ Frame (PlaceFixed.layout P r n H perm) s t := by
  have f := (R.planes false)
  let v := execute (calcOps q g h (PlaceFixed.edge P)) s
  obtain ⟨A,m⟩ := calc_exec (P:=P) hc hr hl hd R.hB f.xyz f.xyy
  let t := execute writeOps v
  obtain ⟨setup,fr⟩ := write_exec perm A R
  have len : (calcOps q g h (PlaceFixed.edge P)).length+writeOps.length=ticks g h (PlaceFixed.edge P) := by
    simp [calcOps,rawInto,high,ticks,Bank.position_length,AspectGate.power_length,
      show (dims q).length=20 by rfl,show low.length=7 by rfl,show writeOps.length=53 by rfl]
    omega
  have go : Exec (code q g h (PlaceFixed.edge P)) s (ticks g h (PlaceFixed.edge P)) t := by
    rw [← len]
    exact .seq (block_exec _ _) (block_exec _ _)
  exact ⟨t,go,go.run_compile text,setup,fun a h₀ h₁ h₂ => (fr a h₀ h₁ h₂).trans (congrFun m a)⟩

end WMI.PivotCache.TwinDual.Cold.Meta
