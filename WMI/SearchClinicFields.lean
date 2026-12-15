import WMI.SearchClinicRead
import WMI.PivotTwinVBank

/-! # Recovering the native numerical crossing input pointers

All dynamic addresses and both chronological correction counts are read
from current suspended dictionaries. The right transpose has stride
ceil((r+1)/L) q for V, not the basis stride ceil(r/L) q. -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost WMI.PivotCache
open WMI.PivotCache.Seed WMI.PivotCache.TwinDual
open WMI.PivotCache.Twin (Engines)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] {q r n H g h b : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h} {perm : Bool → Equiv.Perm (Fin (cols r n))}
  {s t : State b} {B : Twin.Book F r n} {hb : 2^H≤b}

abbrev source (g h r n : ℕ) := Mirror.head (Bank.raw (Twin.side g h false) n) r

structure Fields (P : Engines e η g h) (B : Twin.Book F r n) (t : State b) (H : ℕ)
    (perm : Bool → Equiv.Perm (Fin (cols r n))) : Prop where
  rank : t.reg 211=word b r
  width : t.reg 212=word b (n+r)
  mask : t.reg 214=word b (P.cell n+5)
  left : t.reg 226=word b ((VBank.Z P r n H perm).data false).map
  right : t.reg 227=word b (SlotsInit.index true r n)
  row : t.reg 228=word b (ReverseMirror.Place.map P n)
  k₀ : t.reg 239=word b (B.cache false).history.length
  k₁ : t.reg 240=word b (B.cache true).history.length
  u₀ : t.reg 241=word b (source g h r n)
  su₀ : t.reg 242=word b (Start.leftStride q r)
  v₀ : t.reg 243=word b (Start.right (source g h r n) q r)
  sv₀ : t.reg 244=word b (Rows.stride (cols r n) q (2^H))
  base₀ : t.reg 245=word b (Start.address (source g h r n) q r (cols r n))
  u₁ : t.reg 246=word b (ReverseMirror.Place.u P n)
  v₁ : t.reg 247=word b (VBank.addr P n true)
  su₁ : t.reg 248=word b (Rows.stride r q (2^H))
  base₁ : t.reg 249=word b (ReverseMirror.Place.baseline P n)
  sv₁ : t.reg 250=word b (ReverseV.stride r q H)


open Read

def row : Form := .load (.lit 0)
def natoms : Form := .load (.lit 1)
def layers (P : Engines e η g h) (i : ℕ) : Form :=
  .bin .add (.bin .mul (.lit 2) (.power (PlaceFixed.edge P)))
    (.bin .mul (.lit i) (.power (q+7)))
def area (P : Engines e η g h) (i : ℕ) : Form :=
  .bin .add (layers P 3) (.bin .mul (.lit i) (.power (q+5)))
def regAt (g k : ℕ) : Form := .load (.bin .add (.power g) (.lit k))
def script (P : Engines e η g h) : Script :=
  [(211,row),
   (212,.bin .add natoms row),
   (214,.bin .add (.power P.reserve) (.lit 5)),
   (226,.load (.power 8)),
   (227,.bin .add (.input .inv) (.bin .add row (.bin .add natoms row))),
   (228,layers P 3),
   (239,.load (.power g)),(240,.load (.power h)),
   (241,regAt g 5),(242,regAt g 6),(243,regAt g 7),
   (244,regAt g 4),(245,regAt g 1),
   (246,area P 1),(247,layers P 2),
   (248,.load (.bin .add (regAt 8 1) (.lit 19))),
   (249,area P 3),
   (250,.bin .mul (.bin .shr (.bin .add row (.input .lanes)) (.input .depth)) (.lit q))]

def init : List Op :=
  [.lit 203 1,.load 203 203,.lit 0 2,.alu .add 203 203 0]
def fields (P : Engines e η g h) : Cmd := .seq (block init) (block (Read.code (script P)))
def fieldsFee (P : Engines e η g h) := 4+(Read.code (script P)).length

def stay (j : Reg) := 24≤j.val ∧ j≠185 ∧ j≠203 ∧
  j ∉ ([211,212,214,226,227,228,239,240,241,242,243,244,245,246,247,248,249,250]:List Reg)

def env (s : State b) (r n H : ℕ) : Read.Env b where
  μ := s.mem
  base := n+2
  read := fun
    | .inv => word b (SlotsInit.inv false r n)
    | .lanes => word b (2^H)
    | .depth => word b H

theorem written (I : Present P (VBank.Z P r n H perm) B s H hb)
    (a : s.reg 137=word b (2^H)) (c : s.reg 138=word b H)
    (d : s.reg 178=word b (SlotsInit.inv false r n)) :
    ∃ t, Exec (fields P) s (fieldsFee P) t ∧ t.mem=s.mem ∧
      (∀ j, stay j → t.reg j=s.reg j) ∧
      Written (execute init s) t (script P) (env s r n H) := by
  let u := execute init s
  have ok : Given u (env s r n H) := by
    refine ⟨?_,?_,rfl⟩
    · intro p;cases p
      · exact a
      · exact c
      · exact d
    · change Bin.eval .add (s.mem (word b 1)) (word b 2)=word b (n+2)
      rw [show s.mem (word b 1)=_ from I.cols,wAdd]
  have out := Read.assign ok (show valid (script P)=true from rfl)
  refine ⟨_,.seq (block_exec _ _) (block_exec _ _),out.mem,?_,out⟩
  intro j hj
  have f : j≠0 := by intro eq;subst j;exact (by decide : ¬24≤(0:Reg).val) hj.1
  rw [out.keep _ ⟨.inr hj.1,hj.2.1⟩ hj.2.2.2]
  unfold u init
  simp only [execute_cons,execute_nil,Op.exec,State.put_ne _ _ hj.2.2.1,State.put_ne _ _ f]

private theorem adjacent (I : Present P (VBank.Z P r n H perm) B s H hb) :
    r+2^H < 2^b := by
  have r₀ := I.room.old.pos
  have g₀ := I.room.keylow
  have x := (I.room.keyhigh.trans ((I.room.bankOrder false).trans (I.room.bankStop false))).trans I.room.fit
  have bound := I.room.width
  have y : logUnit (cols r n)≤cols r n+3 := Nat.succ_le_succ (Nat.log2_le_self (cols r n+2))
  unfold SlotsInit.stop at g₀
  unfold cols at *
  omega


private theorem layer (P : Engines e η g h) (r n H j : ℕ) (s : State b) :
    (layers P j).eval (env s r n H)=word b (PlaceFixed.slabBase P n j) := by
  simp only [layers,Form.eval,env,wMul,wAdd]
  rfl

private theorem address (P : Engines e η g h) (r n H j : ℕ) (s : State b) :
    (area P j).eval (env s r n H)=word b (ReverseMirror.Place.region P n j) := by
  change Bin.eval .add ((layers P 3).eval (env s r n H))
    (Bin.eval .mul (word b j) (word b ((n+2)^(q+5))))=_
  rw [layer,wMul,wAdd]
  rfl

private theorem registerAt (s : State b) (r n H g k : ℕ) :
    (regAt g k).eval (env s r n H)=s.mem (word b (Bank.ptr g n+k)) := by
  simp only [regAt,Form.eval,env,wAdd]
  rfl

theorem fields_exec (I : Present P (VBank.Z P r n H perm) B s H hb)
    (a : s.reg 137=word b (2^H)) (c : s.reg 138=word b H)
    (d : s.reg 178=word b (SlotsInit.inv false r n)) :
    ∃ t, Exec (fields P) s (fieldsFee P) t ∧ t.mem=s.mem ∧
      (∀ j, stay j → t.reg j=s.reg j) ∧ Fields P B t H perm := by
  obtain ⟨t,run,mem,fr,W⟩ := written I a c d
  obtain ⟨l,lm,la,_⟩ := (I.one false).packed
  obtain ⟨w,wm,wa,_⟩ := (I.one true).packed
  have keys := I.keys false
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at keys
  have loc : s.mem (word b (Bank.ptr 8 n+1))=
      word b ((VBank.Z P r n H perm).data false).headerAddr := keys.2
  have col : s.mem (word b 1)=word b n := I.cols
  have rang := adjacent I
  have annot := lm.ready.packed.anchors
  refine ⟨t,run,mem,fr,?_⟩
  constructor
  · exact (W.get 0 _ _ rfl).trans I.rows
  · rw [W.get 1 212 (.bin .add natoms row) rfl]
    change Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0))=_
    rw [I.rows,col,wAdd]
  · rw [W.get 2 214 (.bin .add (.power P.reserve) (.lit 5)) rfl]
    exact wAdd (P.cell n) 5
  · exact (W.get 3 _ _ rfl).trans keys.1
  · rw [W.get 4 227 (.bin .add (.input .inv) (.bin .add row (.bin .add natoms row))) rfl]
    change Bin.eval .add (word b (SlotsInit.inv false r n)) (Bin.eval .add (s.mem (word b 0))
      (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0))))=_
    rw [I.rows,col,wAdd,wAdd,wAdd]
    unfold SlotsInit.inv SlotsInit.index
    simp only [Bool.false_eq_true,ite_false,ite_true,zero_mul,Nat.add_zero]
    congr 1
    unfold cols
    omega
  · exact (W.get 5 _ _ rfl).trans (layer P r n H 3 s)
  · exact (W.get 6 _ _ rfl).trans (la.1.trans (by simpa only [CrossBlock.permute_length] using lm.ready.packed.active))
  · exact (W.get 7 _ _ rfl).trans (wa.1.trans (by simpa only [CrossBlock.permute_length] using wm.ready.packed.active))
  · exact (W.get 8 _ _ rfl).trans ((registerAt s r n H g 5).trans (la.2.2.2.2.2.1.trans annot.left))
  · exact (W.get 9 _ _ rfl).trans ((registerAt s r n H g 6).trans (la.2.2.2.2.2.2.1.trans annot.left_stride))
  · exact (W.get 10 _ _ rfl).trans ((registerAt s r n H g 7).trans (la.2.2.2.2.2.2.2.1.trans annot.right))
  · exact (W.get 11 _ _ rfl).trans ((registerAt s r n H g 4).trans (la.2.2.2.2.1.trans annot.dst_stride))
  · exact (W.get 12 _ _ rfl).trans ((registerAt s r n H g 1).trans (la.2.1.trans annot.dest))
  · exact (W.get 13 _ _ rfl).trans (address P r n H 1 s)
  · exact (W.get 14 _ _ rfl).trans (layer P r n H 2 s)
  · rw [W.get 15 248 (.load (.bin .add (regAt 8 1) (.lit 19))) rfl]
    change s.mem (Bin.eval .add ((regAt 8 1).eval (env s r n H)) (word b 19))=_
    rw [registerAt,loc,wAdd]
    exact (I.one false).append.strideWord
  · exact (W.get 16 _ _ rfl).trans (address P r n H 3 s)
  · rw [W.get 17 250 (.bin .mul (.bin .shr (.bin .add row (.input .lanes)) (.input .depth)) (.lit q)) rfl]
    change Bin.eval .mul (Bin.eval .shr (Bin.eval .add (s.mem (word b 0)) (word b (2^H)))
      (word b H)) (word b q)=_
    rw [I.rows,wAdd,ReverseV.quotient_word rang hb,wMul]
    unfold ReverseV.stride Rows.stride Rows.parts
    rw [show r+1+2^H=r+2^H+1 by omega,Nat.add_sub_cancel]

end WMI.Search.Build.Band.Clinic
