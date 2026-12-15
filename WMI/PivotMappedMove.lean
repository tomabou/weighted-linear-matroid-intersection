import WMI.PivotPackedMove
import WMI.PivotPermuteLookup

/-! # A pivot on a frozen priority-ordered packed dictionary
Logical slot maps keep permanent labels. The V append is independent of
the entering column; its existing proof therefore remains applicable.
We look up the physical column before U and use the commutation theorem
to activate the same logical pivot without re-packing its history.
-/
namespace WMI.PivotCache.MappedMove
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n L raw fwd inv mapBase : ℕ}
  {s t : State b} {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b}
  {C : Cache F r (r+n)} {i : Fin r} {j : Fin n}
  {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r}
  {P : Fin (r+n) ≃ Fin (r+n)}

def reread : List Op := [.alu .add 94 100 103,.load 93 94]
def translate : Cmd := .seq (block reread) (.seq (block Position.code) Locate.code)
def code (e : F ≃ Fin q) : Cmd :=
  .seq (PackedPrep.code e) (.seq translate (URefine.commit e))

def translateCost (L col : ℕ) := 2+(2+(6+5*(col/L)))

def ticks (q r k total L logical phys : ℕ) :=
  PackedPrep.ticks q k total L logical+(translateCost L phys+(URefine.ticks q r k+2))

theorem read_label (A : Labels.Args s fwd inv i j)
    (L : Labels.Image s fwd inv (z.swap i j).labels) :
    (execute reread s).reg 93=word b (z.free j).val := by
  change s.mem (Bin.eval .add (s.reg 100) (s.reg 103))=_
  rw [A.labels,A.leaving,wAdd]
  have he := L.fwd (.inl i)
  simpa [Labels.slot,WMI.GX.Layout.swap,WMI.GX.Layout.free] using he

theorem prep_map_saved : Rows.saves 99 (PackedPrep.code e)=true := by
  have hp : Rows.saves 99 (PlaneVAppend.code e)=true :=
    PlaneVRefine.saves e _ (by unfold PlaneVRefine.Preserved;decide)
  have hL : Rows.saves 99 Locate.code=true := Locate.saves _ (by decide)
  simp [PackedPrep.code,Rows.saves,hp,hL,Move.select,Labels.exchange,block,Rows.silent]

theorem translate_saved (a : Reg) (h : PackedPrep.Keep a) :
    Rows.saves a translate=true := by
  have ne (x : Reg) (hx : x.val=93 ∨ x.val=94) : a≠x := by
    intro eq
    subst x
    unfold PackedPrep.Keep PackedPrep.geomReg at h
    omega
  simp [translate,reread,block,Rows.saves,Rows.silent,ne 93 (by decide),ne 94 (by decide),
    Position.saves a (ne 93 (by decide)) (ne 94 (by decide)),PackedPrep.located_saved a h]

private theorem right_change {D : Cache F r (r+n)} (a b' : Fin (r+n)) (i : Fin r)
    (Right : URefine.RightOf e (D.push (D.prepare i a)) s raw L) :
    URefine.RightOf e (D.push (D.prepare i b')) s raw L := by
  intro k p lane hl
  have hk : k.val<D.history.length+1 := by simpa [Cache.push] using k.isLt
  let k₀ : Fin (D.push (D.prepare i a)).history.length := ⟨k.val,by simpa [Cache.push] using hk⟩
  have H := Right k₀ p lane hl
  have eq :
      Gather.rightOperand (D.push (D.prepare i b')) 0 L (Rows.parts (r+n) L) lane k p =
      Gather.rightOperand (D.push (D.prepare i a)) 0 L (Rows.parts (r+n) L) lane k₀ p := by
    unfold Gather.rightOperand
    simp only [Matrix.of_apply]
    by_cases hz : Gather.packetIndex 0 L p.val lane.val<r+n
    · rw [dite_eq_left hz,dite_eq_left hz]
      by_cases hk' : k.val<D.history.length
      · rw [PlaneVRefine.old_right D i b' _ k hk',
            PlaneVRefine.old_right D i a _ k₀ (by exact hk')]
      · rw [PlaneVRefine.fresh_right D i b' _ k hk',
            PlaneVRefine.fresh_right D i a _ k₀ (by exact hk')]
    · rw [dite_eq_right hz,dite_eq_right hz]
  rwa [eq]

theorem exec (H : Mirror.Ready e (CrossBlock.permute P C) s hL hb raw)
    (hk : C.history.length<Cost.blockSize r) (A : Labels.Args s fwd inv i j)
    (I : Labels.Image s fwd inv z.labels)
    (M : Position.Image s mapBase P) (ptr : s.reg 99=word b mapBase)
    (lo : inv+(r+n)≤mapBase) (hi : mapBase+(r+n)≤raw)
    (cols : s.reg 251=word b (r+n)) (lanes : s.reg 252=word b L)
    (eval : C.eval=z.A) :
    ∃ t, Exec (code e) s (ticks q r C.history.length (r+n) L (z.free j).val (P.symm (z.free j)).val) t ∧
      Mirror.Ready e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) t hL hb raw ∧
      Labels.Image t fwd inv (z.swap i j).labels ∧
      Position.Image t mapBase P ∧
      (C.push (C.prepare i (z.free j))).eval=(z.swap i j).A ∧
      (C.push (C.prepare i (z.free j))).history.length≤Cost.blockSize r ∧
      PackedPrep.External s t fwd inv raw (Start.offset (Mirror.head raw r) q r (r+n) L) r n ∧
      PackedMove.Saved s t := by
  let D := CrossBlock.permute P C
  have hkr : D.history.length≤r := by simpa [D] using PackedCommit.count_le (C:=C) hk
  have sep : inv+(r+n)≤raw := lo.trans (by omega)
  obtain ⟨v,he,V,J,_,_,RV,fr⟩ := PackedPrep.exec H hkr A I sep cols lanes
  have pKeep (w : Reg) (hw : PackedPrep.Keep w) : v.reg w=s.reg w :=
    Rows.saved he w (PackedPrep.saves w hw)
  have vA : Labels.Args v fwd inv i j := by
    constructor
    all_goals
      rw [pKeep _ (by unfold PackedPrep.Keep PackedPrep.geomReg;decide)]
      first | exact A.labels | exact A.inverse | exact A.rows | exact A.leaving | exact A.entering
  have Vmap := M.between lo hi fr
  let w := execute reread v
  have wF : Exec (block reread) v 2 w := block_exec _ _
  have wMem : w.mem=v.mem := rfl
  have wM := Vmap.frame (t:=w) (fun a _ _ => congrFun wMem a)
  have wPtr : w.reg 99=word b mapBase := by
    change v.reg 99=_
    rw [Rows.saved he 99 prep_map_saved,ptr]
  obtain ⟨h2,tag,hmem⟩ := Position.lookup wM wPtr (read_label vA J)
  let u := execute Position.code w
  have hU : Exec (block Position.code) w 2 u := h2
  have hLim : r+n<2^b := (PlaneVRefine.more_room e D V hkr).nFit
  have hL' := (pKeep 252 (by unfold PackedPrep.Keep PackedPrep.geomReg; decide)).trans lanes
  obtain ⟨a,ha,aQ,aR,am⟩ := Locate.locate_exec tag
    (show u.reg 252=word b L from hL') hL (hb.trans_lt Nat.lt_two_pow_self)
    ((P.symm (z.free j)).isLt.trans hLim)
  have goA : Exec translate v (translateCost L (P.symm (z.free j)).val) a := .seq wF (.seq hU ha)
  have aMem : a.mem=v.mem := (am.trans hmem).trans wMem
  have aReg (x : Reg) (hx : PackedPrep.Keep x) : a.reg x=v.reg x :=
    Rows.saved goA _ (translate_saved x hx)
  have AV := MirrorFrame.uniform V hkr (fun x _ => congrFun aMem x)
    (PackedPrep.anchor_eq V.packed.anchors (fun x hx => aReg _ (Or.inl hx)))
    ((aReg 85 (by unfold PackedPrep.Keep PackedPrep.geomReg; decide)).trans V.packed.active)
  have aLeft : a.reg 103=word b i.val :=
    (aReg _ (by unfold PackedPrep.Keep PackedPrep.geomReg;decide)).trans vA.leaving
  have R' : URefine.RightOf e (D.push (D.prepare i (z.free j))) a raw L := by
    intro j₀ p lane hLane val
    unfold hit
    rw [aMem]
    exact RV j₀ p lane hLane val
  have Rphys := right_change (z.free j) (P.symm (z.free j)) i R'
  obtain ⟨t,hE,T,F',G'⟩ := URefine.step AV aLeft aQ aR hkr Rphys
  have frU (x : Word b) (hx : x.val < raw ∨ Start.offset (Mirror.head raw r) q r (r+n) L≤x.val) :
      t.mem x=a.mem x := URefine.outside_regions F' hkr x (hx.imp id Or.inr)
  have same : (D.push (D.prepare i (P.symm (z.free j)))) =
      CrossBlock.permute P (C.push (C.prepare i (z.free j))) := by
    simpa [D] using (CrossBlock.permute_pivot P C i (P.symm (z.free j))).symm
  have ext : PackedPrep.External s t fwd inv raw (Start.offset (Mirror.head raw r) q r (r+n) L) r n :=
    fun x hx hR => (frU x hR).trans ((congrFun aMem x).trans (fr x hx hR))
  have save : PackedMove.Saved s t := by
    intro z hz hreg h₈₅ h₂₀₀ h₂₀₁
    exact (G' z hreg h₂₀₀ h₂₀₁ h₈₅).trans ((aReg z hz).trans (pKeep z hz))
  have j' := PackedPrep.labels_keep J sep
    (fun x hx => (frU x (Or.inl hx)).trans (congrFun aMem x))
  refine ⟨t,?_,same ▸ T,j',M.between lo hi ext,?_,?_,ext,save⟩
  · rw [CrossBlock.permute_length] at he
    change Exec (URefine.commit e) a (URefine.ticks q r (CrossBlock.permute P C).history.length+2) t at hE
    rw [CrossBlock.permute_length] at hE
    exact .seq he (.seq goA hE)
  · rw [C.push_eval,eval]
    rfl
  · simpa [Cache.push] using hk


theorem charged {r k q total L a b' : ℕ} (hr : 0<r) (hL : 0<L)
    (ha : a<total) (hb : b'<total) :
    ticks q r k total L a b'+1 ≤ (210+43*q+24*q*q)*(r+Rows.parts total L)*(k+1) := by
  let W := Rows.parts total L
  let X := 200+43*q+24*q*q
  have hOld : PackedMove.ticks q r k total L a+1≤X*(r+W)*(k+1) := by
    have hOld := PackedCommit.charged q k r total L a hL ha hr
    unfold PackedMove.ticks PackedPrep.ticks URefine.ticks
    change _≤X*(r+W)*(k+1) at hOld
    omega
  have hL := Locate.covers_clock hL hb
  change 6+5*(b'/L)≤5*W+1 at hL
  have hN : translateCost L b'≤10*(r+W)*(k+1) := by
    have hCal : translateCost L b'≤10*(r+W) := by unfold translateCost;omega
    exact hCal.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hEq : ticks q r k total L a b'+1=PackedMove.ticks q r k total L a+1+translateCost L b' := by
    unfold ticks PackedMove.ticks
    omega
  rw [hEq]
  refine (Nat.add_le_add hOld hN).trans ?_
  change X*(r+W)*(k+1)+10*(r+W)*(k+1)≤(210+43*q+24*q*q)*(r+W)*(k+1)
  unfold X
  exact le_of_eq (by ring)

end WMI.PivotCache.MappedMove


