import WMI.PackedEvaluation

/-!
# Execute the generated rectangular matrix product on the flat Word-RAM

The finite program emits its own tape, computes the tape length from the
cursor, then runs the fixed arithmetic interpreter. Its only numerical
inputs are packed matrix/literal planes in the declared arena. This
entry point uses geometric power dimensions and digit-order input planes.
-/
namespace WMI.Packed.Generated
open WMI.RAM WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Arena WMI.Packed.Evaluation
open WMI.Packed.Emit WMI.Packed.Walk

variable {F : Type} [CommSemiring F] {m b pc bank A B C scratch z0 h r i j k q : ℕ}
variable {s : State b}

def decoder : List Op :=
  [.mov 6 94,.alu .sub 7 20 94,.lit 9 2,.alu .shr 7 7 9]

def program (c : Codec F) (enc : F ≃ Fin q) (R : Recipe F i j k r) : Cmd :=
  .seq (.op (.mov 94 20)) (.seq (Producer.code R enc)
    (.seq (block decoder) (Tape.program c (·+·) (·*·))))

private theorem saves (enc : F ≃ Fin q) (R : Recipe F i j k r) :
    Rows.saves 94 (Producer.code R enc) = true := by
  have h (side : Stage.Side) : Rows.saves 94 (Round.phase R enc side) = true :=
    Stage.saves _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  have hL := Arena.leaf_saves q r 94 (by decide)
  simp [Producer.code,Producer.lower,Walk.control,Walk.down,Walk.up,Walk.downBody,Walk.upBody,block,Rows.saves,Rows.silent,h,hL]

omit [CommSemiring F] in
private theorem decoder_exec (c : Codec F) {u : State b} {gs : List (Gate m)}
    (hw : Written c s u pc gs) (hpc : u.reg 94 = word b pc)
    (hb : 2 < b) (fit : pc+4*gs.length < 2^b) :
    let t := execute decoder u
    Exec (block decoder) u 4 t ∧
    t.reg 6 = word b pc ∧ t.reg 7 = word b gs.length ∧ t.mem = u.mem := by
  intro t
  refine ⟨block_exec _ _,hpc,?_,rfl⟩
  change Bin.eval .shr (Bin.eval .sub (u.reg 20) (u.reg 94)) (word b 2) = _
  rw [hw.cursor,hpc,wSub fit (by omega),show pc+4*gs.length-pc=4*gs.length by omega]
  have ht : 2 < 2^b := by
    have hh : b < 2^b := Nat.lt_two_pow_self
    omega
  rw [Bin.eval,word_exact ht,ite_eq_left hb,word_exact (by omega),Nat.shiftRight_eq_div_pow]
  congr 1
  omega

theorem exec_generated (c : Codec F) (enc : F ≃ Fin q) (hcq : c.symbols.length = q)
    (R : Recipe F i j k r)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r) (hr : 0 < r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (hs : Space m bank q A B C scratch z0 r h) (H : Entry s bank A B C scratch z0 r h)
    (layout : Layout c m b) (lo : m*c.symbols.length ≤ pc)
    (hh : s.reg 61 = word b h) (hp : s.reg 20 = word b pc) (hb : 2 < b)
    (fh : h < 2^b) (fs : r^h < 2^b) (fit : pc+4*Producer.budget i j k r h < 2^b) :
    ∃ t steps, Exec (program c enc R) s steps t ∧
      steps ≤ 11+(743+2*(13+cost c))*TensorSeeds.work i j k r h ∧
      ∀ (lane : Fin b) (v : Values F m) (x y : ℕ → F)
        (M : Recipe.Mat F i k h) (N : Recipe.Mat F k j h),
        Represents c s lane v → Constants v enc bank z0 →
        Apply.Slab v A 1 ((i*k)^h) (fun _ => x) →
        Apply.Slab v B 1 ((k*j)^h) (fun _ => y) →
        Digits.Holds M x → Digits.Holds N y →
        ∀ (u : Fin (i^h)) (w : Fin (j^h)) (wire : Fin m),
          wire.val = C+(Digits.addr i j h (u,w)).val →
          Enc c t (base c b wire) lane ((M*N) u w) := by
  let u := (Op.mov 94 20).exec s
  have Hu : Entry u bank A B C scratch z0 r h :=
    ⟨H.coeff,H.left,H.right,H.out,H.heap,H.zero,H.stride⟩
  obtain ⟨w,steps,gs,he,hcost,hg,hw,hsem⟩ := Producer.emit_program c enc hcq R hi hj hk hr hs
    Hu hh hp fh fs fit.le
  have hcap := (Rows.saved he 94 (saves enc R)).trans (show u.reg 94 = word b pc from hp)
  have hfit : pc+4*gs.length < 2^b := by rwa [hg]
  obtain ⟨hDec,hAddr,hLen,hmem⟩ := decoder_exec c hw hcap hb hfit
  let a := execute decoder w
  have hload : Loaded c a pc gs := Producer.moveLoaded (u:=a) hmem hw.data
  obtain ⟨t,hex,hcpu,_,hEval⟩ := program_exec (·+·) (·*·) gs layout hload lo hfit.le hAddr hLen
  have hf0 := Schedule.total h₁ h₂ h₃ h₄ (Producer.aligned i j k r) h
  have hg0 := Schedule.record_bound h₁ h₂ h₃ hr 0 h
  have hgb : gs.length ≤ 2*TensorSeeds.work i j k r h := by
    rw [hg,Producer.budget]
    simpa using hg0
  have hex' : Exec (program c enc R) s (1+(steps+(4+(1+ticks c gs)))) t :=
    .seq .op (.seq he (.seq hDec hex))
  refine ⟨t,_,hex',?_,?_⟩
  · have h1 := Nat.mul_le_mul_right (13+cost c) hgb
    norm_num at hf0
    have H1 : gs.length*(13+cost c) ≤ (2*(13+cost c))*TensorSeeds.work i j k r h := by
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h1
    rw [Nat.add_mul]
    omega
  · intro lane v x y M N hv hc hl hr' hm hn row col wire hw'
    have hRep : Represents c a lane v := by
      intro z val hv' x
      have hslot : (slot c (base c b z) x).val < pc := by
        have hm := Nat.mul_le_mul_right c.symbols.length (Nat.succ_le_of_lt z.isLt)
        have hn := layout.small x
        rw [Nat.succ_mul] at hm
        unfold slot base
        rw [wAdd,word_exact (by omega)]
        omega
      change (w.mem (slot c (base c b z) x)).val.testBit lane.val = true ↔ x = val
      rw [hw.frame _ (Or.inl hslot)]
      exact hv z val hv' x
    have hrOut := (upward_correct R enc hi hj hr hsem hc x y hl hr').2
    have hmul := Digits.complete R hr hm hn row col
    have addrLt := (Digits.addr i j h (row,col)).isLt
    have res := hrOut 0 (by simp) _ addrLt wire (by simpa using hw')
    exact hEval lane v hRep wire _ (res.trans (congrArg some hmul))

end WMI.Packed.Generated

