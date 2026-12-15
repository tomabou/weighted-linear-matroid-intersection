import WMI.PivotReverseVGuard
import WMI.TwinSlabBounds
import WMI.PivotTwinDualEnter

/-! Physically placed V-transpose extension of the two packed dictionaries.
Code computes arena addresses from fixed powers of the instance header and
loads the active dyadic depth from the two ordinary view records. -/
namespace WMI.PivotCache.TwinDual.VBank
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H g h : ℕ} {s t : State b}
  {e : F ≃ Fin q} {B : Book F r n} {η : ℝ} {P : Engines e η g h}
  {hb : 2^H≤b} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {x : Bool}

def slot (x : Bool) := if x then 2 else 1
def addr (P : Engines e η g h) (n : ℕ) (x : Bool) := PlaceFixed.slabBase P n (slot x)
abbrev Z (P : Engines e η g h) (r n H : ℕ) :=
  PlaceFixed.layout P r n H

structure Live (P : Engines e η g h) (B : Book F r n) (s : State b) (H : ℕ)
    (hb : 2^H≤b) (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) : Prop where
  axes : Present P (Z P r n H perm) B s H hb
  factor : ∀ x, ReverseV.Image e (CrossBlock.permute (perm x) (B.cache x)) s (addr P n x) H hb

theorem initial (I : Present P (Z P r n H perm) B s H hb) (empty : B.Empty) :
    Live P B s H hb perm :=
  ⟨I,fun x => ReverseV.empty (by simpa only [CrossBlock.permute_length,Twin.Book.used] using empty x)⟩

theorem after (R : Room P (Z P r n H perm) H b) (hL : 2^H≤n+2) (x : Bool) :
    stop (Z P r n H perm) q H≤addr P n x := by
  have a := PlaceFixed.slab_after_reverse P R.old hL perm
  apply a.trans
  cases x
  · simp [addr,slot]
  · simp [addr,slot,PlaceFixed.slabBase]
    omega

theorem slab_guard (R : Room P (Z P r n H perm) H b) (x : Bool) (fit : P.cell n≤2^b) :
    addr P n x+(cols r n+1)*ReverseV.stride r q H≤2^b := by
  have d := PlaceFixed.vTranspose_guard_fits (H:=H) R.old
  have N := PlaceFixed.slab_limit P R.old
  unfold addr PlaceFixed.slabBase at N ⊢
  cases x <;> simp [slot,ReverseV.stride] at * <;> omega

def place (P : Engines e η g h) (x : Bool) : Cmd :=
  .seq (keysCode 8 x)
    (.seq (block ReverseEager.loadMeta)
      (.seq (block (Bank.position (PlaceFixed.edge P)))
        (.seq (block [.mov 241 245,.alu .add 242 90 90])
          (.seq (block (AspectGate.power (q+7)))
            (block [.lit 240 (slot x),.alu .mul 240 240 185,.alu .add 240 242 240])))))

def portFee (P : Engines e η g h) := PlaceFixed.edge P+q+47

theorem place_exec (I : Present P (Z P r n H perm) B s H hb) :
    ∃ t, Exec (place P x) s (portFee P) t ∧ t.mem=s.mem ∧
      ReverseV.NativePort t (addr P n x) H ∧ Bank.Controls s t := by
  obtain ⟨u,go,um,_,up,uc⟩ := keys_exec (x:=x) I (PlaceFixed.key_slot P perm)
  let v := execute ReverseEager.loadMeta u
  let R := I.room
  let S := (Z P r n H perm).data x
  have f : S.headerAddr+25≤2^b :=
    (R.metaHi x).trans (((R.bankOrder false).trans (R.bankStop false)).trans R.fit)
  have hd := (I.one x).refresh.keep (t:=u) f (fun a _ _ => congrFun um a)
  have hH := (ReverseEager.meta_loaded hd up).depth
  have vm : v.mem=s.mem := um
  have h : Bank.Header v n := (congrFun vm _).trans I.cols
  obtain ⟨fX,wm,ws⟩ := Bank.position_exec (PlaceFixed.edge P) h
  let w := execute (Bank.position (PlaceFixed.edge P)) v
  have wH : w.reg 245=word b H := (ws _ (by decide) (by decide) (by decide) (by decide)).trans hH
  have gas : w.reg 203=word b (n+2) := by
    simp only [w,Bank.position,execute_append]
    change (execute (AspectGate.power (PlaceFixed.edge P)) (execute Bank.move v)).reg 203=_
    rw [AspectGate.power_frame _ (by decide)]
    change Bin.eval .add (v.mem (word b 1)) (word b 2)=_
    rw [show v.mem (word b 1)=_ from h,wAdd]
  let y := execute [.mov 241 245,.alu .add 242 90 90] w
  have xy : y.reg 242=word b (2*PlaceFixed.X P n) := by
    change Bin.eval .add (w.reg 90) (w.reg 90)=_
    rw [fX.2,wAdd]
    unfold PlaceFixed.X Bank.ptr
    congr 1
    omega
  let z := execute (AspectGate.power (q+7)) y
  have pow : z.reg 185=word b (PlaceFixed.slabWidth q n) := AspectGate.power_exact _ gas
  have zz (j : Reg) (hj : j≠185) : z.reg j=y.reg j := AspectGate.power_frame _ hj
  let t := execute [.lit 240 (slot x),.alu .mul 240 240 185,.alu .add 240 242 240] z
  have address : t.reg 240=word b (addr P n x) := by
    change Bin.eval .add (z.reg 242) (Bin.eval .mul (word b (slot x)) (z.reg 185))=_
    rw [zz 242 (by decide),xy,pow,wMul,wAdd]
    rfl
  have depth : t.reg 241=word b H := (zz _ (by decide)).trans wH
  have mm : t.mem=s.mem := (AspectGate.power_mem _).trans (wm.trans vm)
  have ex : Exec (place P x) s (portFee P) t := by
    rw [show portFee P=(8+12)+(8+((PlaceFixed.edge P+6)+(2+((q+7+1)+3)))) by unfold portFee;omega,
      ←Bank.position_length (PlaceFixed.edge P),←AspectGate.power_length (q+7)]
    exact .seq go (.seq (block_exec _ _) (.seq (block_exec _ _)
      (.seq (block_exec _ _) (.seq (block_exec _ _) (block_exec _ _)))))
  refine ⟨t,ex,mm,⟨address,depth⟩,?_⟩
  intro j hj
  have z' : z.reg j=w.reg j := by
    have K : j≠185 ∧ j≠241 ∧ j≠242 := by
      simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> decide
    rw [zz _ K.1]
    exact (State.put_ne _ _ K.2.2).trans (State.put_ne _ _ K.2.1)
  have t' : t.reg j=z.reg j := by
    have K : j≠240 := by
      simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> decide
    exact (State.put_ne _ _ K).trans ((State.put_ne _ _ K).trans (State.put_ne _ _ K))
  exact t'.trans (z'.trans ((Bank.controls_resume (fun a _ a₀ a₁ a₂ a₃ => ws a a₀ a₁ a₂ a₃) j hj).trans
    ((ReverseEager.loadMeta_controls u j hj).trans (uc j hj))))

end WMI.PivotCache.TwinDual.VBank
