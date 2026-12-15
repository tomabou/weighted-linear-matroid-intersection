import WMI.PackedTransfer
import WMI.PackedGenerated

/-!
# A single machine program assembling input, product and output records

r124..126 hold the two original matrix wire offsets and output offset,
r127..129 the three unpadded dimensions. Arena anchors and the power
height are as in `Arena.Entry`. r94 and r130 save the start PC and height.
The program computes all row/column digit conversions, both operand
paddings and the output conversion, then interprets the resulting tape.
-/
namespace WMI.Packed.Transfer
open WMI.RAM WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Form WMI.Packed.Arena
open WMI.Packed.Evaluation WMI.Packed.Emit WMI.Packed.Walk

variable {F : Type} {m bank q A B C scratch z r h i j k p l w X Y Z pc b : ℕ}
variable {s : State b}

structure Targets (s : State b) (X Y Z p l w : ℕ) : Prop where
  x : s.reg 124 = word b X
  y : s.reg 125 = word b Y
  out : s.reg 126 = word b Z
  rows : s.reg 127 = word b p
  inner : s.reg 128 = word b l
  cols : s.reg 129 = word b w

def left : List Op := [.mov 112 124,.mov 113 90,.mov 114 127,.mov 115 128]
def right : List Op := [.mov 112 125,.mov 113 91,.mov 114 128,.mov 115 129]
def back : List Op := [.mov 112 92,.mov 113 126,.lit 114 0,.lit 115 0,.mov 61 130]

def inputs (q i j k : ℕ) :=
  Cmd.seq (block left) (.seq (Permute.code true q i k)
    (.seq (block right) (Permute.code true q k j)))

variable (H : Room m bank q A B C scratch z r h i j k p l w X Y Z)

private theorem inputs_exec (c : Codec F)
    (E : Entry s bank A B C scratch z r h) (T : Targets s X Y Z p l w)
    (hh : s.reg 61 = word b h) (hp : s.reg 20 = word b pc)
    (hb : 1 < 2^b) (fh : h < 2^b) (fi : i^h < 2^b) (fj : j^h < 2^b) (fk : k^h < 2^b)
    (fit : pc+4*(Permute.total i k h+Permute.total k j h) ≤ 2^b) :
    ∃ t n, Exec (inputs c.symbols.length i j k) s n t ∧
      n ≤ 8+Permute.charge i k h+Permute.charge k j h ∧
      Written c s t pc (Permute.tape H.left ++ Permute.tape H.right) ∧
      Entry t bank A B C scratch z r h ∧ t.reg 61 = word b h := by
  have hL : Permute.Ready (execute left s) X A z p l h :=
    ⟨T.x,E.left,E.zero,T.rows,T.inner,hh⟩
  obtain ⟨u,n,eu,nu,wu,pu⟩ := Permute.exec H.left c hL hp fi fk fh hb (by omega)
  have ex : Exec (.seq (block left) (Permute.code true c.symbols.length i k)) s (4+n) u :=
    .seq (block_exec _ _) eu
  have hR : Permute.Ready (execute right u) Y B z l w h :=
    ⟨(Rows.saved ex 125 rfl).trans T.y,(Rows.saved ex 91 rfl).trans E.right,pu.zero,
      (Rows.saved ex 128 rfl).trans T.inner,(Rows.saved ex 129 rfl).trans T.cols,pu.depth⟩
  have hw : Written c s u pc (Permute.tape H.left) := ⟨wu.fit,wu.data,wu.frame,wu.cursor⟩
  obtain ⟨v,t,ev,nv,wv,pv⟩ := Permute.exec H.right c hR hw.cursor fk fj fh hb
    (by rw [Permute.tape_length]; omega)
  have hw' : Written c u v (pc+4*(Permute.tape H.left).length) (Permute.tape H.right) :=
    ⟨wv.fit,wv.data,wv.frame,wv.cursor⟩
  have e : Exec (inputs c.symbols.length i j k) s (4+(n+(4+t))) v :=
    .seq (block_exec _ _) (.seq eu (.seq (block_exec _ _) ev))
  exact ⟨v,_,e,by omega,hw.append hw',
    ⟨(Rows.saved e 50 rfl).trans E.coeff,(Rows.saved e 90 rfl).trans E.left,
      (Rows.saved e 91 rfl).trans E.right,(Rows.saved e 92 rfl).trans E.out,
      (Rows.saved e 86 rfl).trans E.heap,pv.zero,(Rows.saved e 93 rfl).trans E.stride⟩,pv.depth⟩

variable [CommSemiring F]

def stash : List Op := [.mov 94 20,.mov 130 61]

def writeAll (R : Recipe F i j k r) (enc : F ≃ Fin q) : Cmd :=
  .seq (block stash) (.seq (inputs q i j k) (.seq (Producer.code R enc)
    (.seq (block back) (Permute.code false q i j))))

private theorem producer_saves (R : Recipe F i j k r) (enc : F ≃ Fin q) (t : Reg)
    (ht : t.val = 56 ∨ 90 ≤ t.val) :
    Rows.saves t (Producer.code R enc) = true := by
  have hs (side : Stage.Side) : Rows.saves t (Round.phase R enc side) = true :=
    Stage.saves _ _ _ _ _ _ _ _ _ (by omega)
      (by intro he; rw [he] at ht; omega)
  have hl := Arena.leaf_saves q r t (by omega)
  simp only [Producer.code,Producer.lower,Walk.control,Walk.down,Walk.up,Walk.downBody,Walk.upBody,
    block,Rows.saves,Rows.silent,hs,hl,Bool.and_eq_true,bne_iff_ne,ne_eq,Fin.ext_iff]
  norm_num
  repeat' apply And.intro
  all_goals omega

def permCost (i j k h : ℕ) :=
  Permute.charge i k h+Permute.charge k j h+Permute.charge i j h

theorem emit_all (c : Codec F) (enc : F ≃ Fin q) (hcq : c.symbols.length = q)
    (R : Recipe F i j k r)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (E : Entry s bank A B C scratch z r h) (T : Targets s X Y Z p l w)
    (hh : s.reg 61 = word b h) (hp : s.reg 20 = word b pc)
    (hb : 1 < 2^b) (fh : h < 2^b) (fs : r^h < 2^b)
    (fit : pc+4*records i j k r h ≤ 2^b) :
    ∃ t n gs, Exec (writeAll R enc) s n t ∧
      n ≤ 19+permCost i j k h+743*TensorSeeds.work i j k r h ∧
      Written c s t pc (tape H gs) ∧ t.reg 94 = word b pc ∧
      gs.length = Producer.budget i j k r h ∧ Producer.Upward R enc H.space 0 h gs := by
  subst q
  have fi := (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right i h₃).trans hi) h).trans_lt fs
  have fj := (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left j h₃).trans hj) h).trans_lt fs
  have fk := (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right k h₂).trans hj) h).trans_lt fs
  let d := execute stash s
  have en : Entry d bank A B C scratch z r h :=
    ⟨E.coeff,E.left,E.right,E.out,E.heap,E.zero,E.stride⟩
  have tg : Targets d X Y Z p l w := ⟨T.x,T.y,T.out,T.rows,T.inner,T.cols⟩
  unfold records at fit
  obtain ⟨u,n,eu,nu,wu,pu,hu⟩ := inputs_exec H c en tg hh hp hb fh fi fj fk (by omega)
  let start := Permute.tape H.left ++ Permute.tape H.right
  have len : start.length = Permute.total i k h + Permute.total k j h :=
    by simp [start]
  have hwu : Written c s u pc start := ⟨wu.fit,wu.data,wu.frame,wu.cursor⟩
  obtain ⟨v,t,gs,ev,nv,hg,wv,pv⟩ := Producer.emit_program c enc rfl R hi hj hk
    (by omega) H.space pu hu hwu.cursor fh fs (by rw [len]; omega)
  have hv : Permute.Ready (execute back v) C Z z 0 0 h :=
    ⟨(Rows.saved ev 92 (producer_saves R enc 92 (by decide))).trans pu.out,
      (Rows.saved ev 126 (producer_saves R enc 126 (by decide))).trans
        ((Rows.saved eu 126 rfl).trans T.out),
      (Rows.saved ev 56 (producer_saves R enc 56 (by decide))).trans pu.zero,rfl,rfl,
      (Rows.saved ev 130 (producer_saves R enc 130 (by decide))).trans
        ((Rows.saved eu 130 rfl).trans hh)⟩
  have hcomb := hwu.append wv
  obtain ⟨t',t₀,et,nt,wt,_⟩ := Permute.exec H.out c hv hcomb.cursor fi fj fh hb
    (by rw [List.length_append,len,hg]; omega)
  have wt' : Written c v t' (pc+4*(start++gs).length) (Permute.tape H.out) :=
    ⟨wt.fit,wt.data,wt.frame,wt.cursor⟩
  have hs := Schedule.total h₁ h₂ h₃ h₄ (Producer.aligned i j k r) h
  norm_num at hs
  have ex : Exec (writeAll R enc) s (2+(n+(t+(5+t₀)))) t' :=
    .seq (block_exec _ _) (.seq eu (.seq ev (.seq (block_exec _ _) et)))
  have hpc : t'.reg 94 = word b pc :=
    (Rows.saved et 94 rfl).trans ((Rows.saved ev 94 (producer_saves R enc 94 (by decide))).trans
      ((Rows.saved eu 94 rfl).trans hp))
  exact ⟨t',_,gs,ex,by unfold permCost; omega,hcomb.append wt',hpc,hg,pv⟩

def code (c : Codec F) (R : Recipe F i j k r) (enc : F ≃ Fin q) : Cmd :=
  .seq (writeAll R enc) (.seq (block Generated.decoder) (Tape.program c (·+·) (·*·)))

def charge (c : Codec F) (i j k r h : ℕ) :=
  25+permCost i j k h+743*TensorSeeds.work i j k r h+records i j k r h*(13+Tape.cost c)

omit [CommSemiring F] in
private theorem count {c : Codec F} {t : State b} {gs : List (Gate m)}
    (hw : Written c s t pc gs) (hpc : t.reg 94 = word b pc)
    (hb : 2 < b) (fit : pc+4*gs.length < 2^b) :
    (execute Generated.decoder t).reg 7 = word b gs.length := by
  change Bin.eval .shr (Bin.eval .sub (t.reg 20) (t.reg 94)) (word b 2) = _
  rw [hw.cursor,hpc,wSub fit (by omega),show pc+4*gs.length-pc=4*gs.length by omega]
  have ht : 2 < 2^b := hb.trans Nat.lt_two_pow_self
  rw [Bin.eval,word_exact ht,ite_eq_left hb,word_exact (by omega),Nat.shiftRight_eq_div_pow]
  congr 1
  omega

omit [CommSemiring F] in
private theorem reframe {c : Codec F} {t : State b} {gs : List (Gate m)}
    (hw : Written c s t pc gs) (lo : m*c.symbols.length ≤ pc) (layout : Layout c m b)
    {lane : Fin b} {d : Values F m} (hv : Represents c s lane d) :
    Represents c (execute Generated.decoder t) lane d := by
  intro w val hval x
  have slotLt := (layout.bound w x).trans_le lo
  change (t.mem (slot c (base c b w) x)).val.testBit lane.val = true ↔ x = val
  rw [hw.frame _ (Or.inl slotLt)]
  exact hv w val hval x

/-- The starting matrices are row-major packed wires of their actual
dimensions. No initial tensor order, input padding, or tape is required.
For a product of p-by-l and l-by-w, the final row stride is j^h. -/
theorem exec_all (c : Codec F) (enc : F ≃ Fin q) (hcq : c.symbols.length = q)
    (R : Recipe F i j k r)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (E : Entry s bank A B C scratch z r h) (T : Targets s X Y Z p l w)
    (hh : s.reg 61 = word b h) (hp : s.reg 20 = word b pc)
    (layout : Layout c m b) (lo : m*c.symbols.length ≤ pc)
    (hb : 2 < b) (fh : h < 2^b) (fs : r^h < 2^b)
    (fit : pc+4*records i j k r h < 2^b) (room : Room m bank q A B C scratch z r h i j k p l w X Y Z) :
    ∃ t n, Exec (code c R enc) s n t ∧ n ≤ charge c i j k r h ∧
      ∀ (lane : Fin b) (d : Values F m)
        (M : Matrix (Fin p) (Fin l) F) (N : Matrix (Fin l) (Fin w) F),
        Represents c s lane d → Constants d enc bank z → flat d X M → flat d Y N →
        ∀ (row : Fin p) (col : Fin w) (wire : Fin m), wire.val = Z+(row.val*j^h+col.val) →
          Enc c t (base c b wire) lane ((M*N) row col) := by
  obtain ⟨u,n,gs,eu,nu,hw,hpc,hg,hu⟩ := emit_all room c enc hcq R hi hj hk h₁ h₂ h₃ h₄ E T hh hp
    ((show 1 < b by omega).trans Nat.lt_two_pow_self) fh fs fit.le
  have hf : pc+4*(tape room gs).length < 2^b := by rwa [length room hg]
  let v := execute Generated.decoder u
  have hv : Loaded c v pc (tape room gs) := Producer.moveLoaded (u:=v) (v:=u) rfl hw.data
  obtain ⟨t,et,nt,_,res⟩ := Tape.program_exec (·+·) (·*·) _ layout hv lo hf.le hpc
    (count hw hpc hb hf)
  refine ⟨t,_,.seq eu (.seq (block_exec _ _) et),?_,?_⟩
  · unfold charge
    rw [length room hg] at nt
    have : Generated.decoder.length = 4 := rfl
    omega
  · intro lane d M N hd hc hM hN row col wire he
    exact res lane d (reframe hw lo layout hd) wire _
      (effect room R hi hj (by omega) hu hc M N hM hN row col wire he)

end WMI.Packed.Transfer
