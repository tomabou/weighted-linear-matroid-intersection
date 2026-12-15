import WMI.PackedGenerated

/-! # Arena allocation before size-uniform matrix multiplication -/
namespace WMI.Packed.Boot
open WMI.RAM WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Arena WMI.Packed.Evaluation
open WMI.Packed.Walk
variable {F : Type} [CommSemiring F] {m b pc bank z0 h r i j k q : ℕ}
variable {s : State b}

def program (c : Codec F) (enc : F ≃ Fin q) (R : Recipe F i j k r) : Cmd :=
  .seq (Arena.prepare q r) (Generated.program c enc R)

theorem boot_exec (c : Codec F) (enc : F ≃ Fin q) (hcq : c.symbols.length = q)
    (R : Recipe F i j k r) (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (hw : Arena.wires bank q r h ≤ m) (hz : z0 < bank+q)
    (layout : Layout c m b) (lo : m*c.symbols.length ≤ pc)
    (h₅ : s.reg 50 = word b bank) (hz' : s.reg 56 = word b z0)
    (hh : s.reg 61 = word b h) (hp : s.reg 20 = word b pc)
    (hb : 2 < b) (fh : h < 2^b) (fs : r^h < 2^b) (fit : pc+4*Producer.budget i j k r h < 2^b) :
    ∃ t steps, Exec (program c enc R) s steps t ∧
      steps ≤ 25+4*h+(743+2*(13+cost c))*TensorSeeds.work i j k r h ∧
      ∀ (lane : Fin b) (v : Values F m) (x y : ℕ → F)
        (M : Recipe.Mat F i k h) (N : Recipe.Mat F k j h),
        Represents c s lane v → Constants v enc bank z0 →
        Apply.Slab v (first bank q) 1 ((i*k)^h) (fun _ => x) →
        Apply.Slab v (second bank q r h) 1 ((k*j)^h) (fun _ => y) →
        Digits.Holds M x → Digits.Holds N y →
        ∀ (u : Fin (i^h)) (w : Fin (j^h)) (wire : Fin m),
          wire.val = output bank q r h+(Digits.addr i j h (u,w)).val →
          Enc c t (base c b wire) lane ((M*N) u w) := by
  obtain ⟨u,he,hEntry,hpc,hh',hm⟩ := prepare_exec q r h₅ hz' hp hh fh
  obtain ⟨t,steps,hr,hbound,hOut⟩ := Generated.exec_generated c enc hcq R hi hj hk (by omega) h₁ h₂ h₃ h₄
    (allocated hz hw) hEntry layout lo hh' hpc hb fh fs fit
  refine ⟨t,_,.seq he hr,by omega,?_⟩
  intro lane v x y M N hv
  refine hOut lane v x y M N ?_
  intro wire val hva z
  change (u.mem _).val.testBit lane.val = true ↔ z = val
  rw [hm]
  exact hv wire val hva z

end WMI.Packed.Boot

