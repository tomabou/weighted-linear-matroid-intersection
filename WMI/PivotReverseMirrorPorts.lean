import WMI.PivotReverseMirrorGuard
import WMI.PivotReverseMirrorPlace
import WMI.PivotTwinVBank

/-! The independent frozen-row mirror addresses are computed by real
instructions from the dimension header and the existing live lane-depth
record. The updater receives neither a host pointer nor a free placement. -/
namespace WMI.PivotCache.ReverseMirror.Place
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Seed WMI.Cost
open WMI.PivotCache.Twin (Engines Book)
open WMI.PivotCache.TwinDual
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] {q r n H g h b : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {B : Book F r n} {s t : State b} {hb : 2^H≤b}

def placePrefix : List Op :=
  [.alu .add 244 240 185,.mov 242 241,.lit 247 0,.load 245 247,
    .alu .add 245 245 245,.alu .add 245 244 245]

def placeSuffix : List Op :=
  [.alu .add 246 244 185,.alu .add 237 246 185,
    .alu .add 238 237 185,.alu .add 239 238 185]

def setup (P : Engines e η g h) :=
  Cmd.seq (VBank.place P true) (.seq (block Bank.move) (.seq (block (AspectGate.power (q+7)))
    (.seq (block placePrefix) (.seq (block (AspectGate.power (q+5))) (block placeSuffix)))))

def setupFee (P : Engines e η g h) := VBank.portFee P+2*q+28

theorem setup_exec (I : Present P (VBank.Z P r n H perm) B s H hb) :
    ∃ t, Exec (setup P) s (setupFee P) t ∧ t.mem=s.mem ∧
      GuardPorts t (stage P n) (baseline P n) (tile P n) H (map P n) (packets P r n) ∧
      t.reg 246=word b (u P n) ∧ Bank.Controls s t := by
  obtain ⟨v,E,vm,V,ctrl⟩ := VBank.place_exec (x:=true) I
  let y := execute Bank.move v
  have ygas : y.reg 203=word b (n+2) := by
    change Bin.eval .add (v.mem (word b 1)) (word b 2)=_
    rw [vm,I.cols,wAdd]
  let z := execute (AspectGate.power (q+7)) y
  have z185 : z.reg 185=word b (PlaceFixed.slabWidth q n) := AspectGate.power_exact _ ygas
  have z240 : z.reg 240=word b (VBank.addr P n true) :=
    (AspectGate.power_frame _ (by decide)).trans V.destination
  have z241 : z.reg 241=word b H := (AspectGate.power_frame _ (by decide)).trans V.depth
  have zm : z.mem=s.mem := (AspectGate.power_mem _).trans vm
  let x := execute placePrefix z
  have x244 : x.reg 244=word b (map P n) := by
    change Bin.eval .add (z.reg 240) (z.reg 185)=_
    rw [z240,z185,wAdd]
    unfold VBank.addr map start VBank.slot PlaceFixed.slabBase
    congr 1
    simp
    omega
  have x245 : x.reg 245=word b (packets P r n) := by
    change Bin.eval .add (Bin.eval .add (z.reg 240) (z.reg 185))
      (Bin.eval .add (z.mem (word b 0)) (z.mem (word b 0)))=_
    rw [show Bin.eval .add (z.reg 240) (z.reg 185)=_ from x244,zm,I.rows,wAdd,wAdd]
    unfold packets map
    congr 1
    omega
  have x242 : x.reg 242=word b H := z241
  let a := execute (AspectGate.power (q+5)) x
  have xgas : x.reg 203=word b (n+2) :=
    (AspectGate.power_frame _ (by decide) : z.reg 203=y.reg 203).trans ygas
  have a185 : a.reg 185=word b (unit q n) := AspectGate.power_exact _ xgas
  have a244 := (AspectGate.power_frame (j:=244) (q+5) (s:=x) (by decide)).trans x244
  have a245 := (AspectGate.power_frame (j:=245) (q+5) (s:=x) (by decide)).trans x245
  have a242 := (AspectGate.power_frame (j:=242) (q+5) (s:=x) (by decide)).trans x242
  let t := execute placeSuffix a
  have t246 : t.reg 246=word b (u P n) := by
    change Bin.eval .add (a.reg 244) (a.reg 185)=_
    rw [a244,a185,wAdd]
    simp [map,u,region]
  have t237 : t.reg 237=word b (stage P n) := by
    change Bin.eval .add (Bin.eval .add (a.reg 244) (a.reg 185)) (a.reg 185)=_
    rw [a244,a185,wAdd,wAdd]
    unfold map stage region
    congr 1
    omega
  have t238 : t.reg 238=word b (baseline P n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (a.reg 244) (a.reg 185)) (a.reg 185)) (a.reg 185)=_
    rw [a244,a185,wAdd,wAdd,wAdd]
    unfold map baseline region
    congr 1
    omega
  have t239 : t.reg 239=word b (tile P n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add (a.reg 244) (a.reg 185))
      (a.reg 185)) (a.reg 185)) (a.reg 185)=_
    rw [a244,a185,wAdd,wAdd,wAdd,wAdd]
    unfold map tile region
    congr 1
    omega
  have tc : Exec (setup P) s (setupFee P) t := by
    rw [show setupFee P=VBank.portFee P+(4+((q+7+1)+(6+((q+5+1)+4)))) by unfold setupFee;omega,
      ←AspectGate.power_length (q+7),←AspectGate.power_length (q+5)]
    exact .seq E (.seq (block_exec _ _) (.seq (block_exec _ _) (.seq (block_exec _ _)
      (.seq (block_exec _ _) (block_exec _ _)))))
  refine ⟨t,tc,(AspectGate.power_mem _).trans zm,⟨t237,t238,t239,a242,a244,a245⟩,t246,?_⟩
  intro j hj
  have range : 91<j.val ∧ j.val<180 := by
    simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with e|e|e|e|e|e|e|e|e|e|e <;> subst j <;> decide
  have ns (i : Reg) (hi : 180 ≤ i.val ∨ i.val≤90) : j≠i := by
    intro eq
    subst i
    omega
  have aF : a.reg j=x.reg j := AspectGate.power_frame _ (ns _ (by decide))
  have zF : z.reg j=y.reg j := AspectGate.power_frame _ (ns _ (by decide))
  have xF : x.reg j=z.reg j := by
    simp [x,placePrefix,execute_cons,execute_nil,Op.exec,State.put_ne,
      ns 244 (by decide),ns 242 (by decide),ns 247 (by decide),ns 245 (by decide)]
  have yF : y.reg j=v.reg j := by
    simp [y,Bank.move,execute_cons,execute_nil,Op.exec,State.put_ne,
      ns 89 (by decide),ns 90 (by decide),ns 203 (by decide)]
  have tF : t.reg j=a.reg j := by
    simp [t,placeSuffix,execute_cons,execute_nil,Op.exec,State.put_ne,
      ns 246 (by decide),ns 237 (by decide),ns 238 (by decide),ns 239 (by decide)]
  exact tF.trans (aF.trans (xF.trans (zF.trans (yF.trans (ctrl j hj)))))

end WMI.PivotCache.ReverseMirror.Place
