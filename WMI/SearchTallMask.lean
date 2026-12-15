import WMI.SearchTallSelect

/-!
# Zeroing only unused lanes after the compact transpose

The arithmetic kernel requires fully decoded field zero on the final
partial packet. The unpadded dimensions of both axes remain the exact
size of the original request. The masked pass costs only O(q k).
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Zero K]

def expand (X : Fin a → Fin k → K) (j : Fin k) (i : ℕ) := if hi : i<a then X ⟨i,hi⟩ j else 0
def Full (enc : K ≃ Fin q) (s : State b) (d H : ℕ) (X : Fin a → Fin k → K) :=
  Slice.Output enc s d 0 (2^H) k (Rows.parts a (2^H)) (expand X)

theorem extent (ha : 0<a) :
    TailRows.last a H*2^H+TailRows.valid a H=a := by
  rw [TailRows.last,TailRows.valid,Nat.mul_comm,← Nat.add_assoc,Nat.div_add_mod]
  omega

theorem partial_image (ha : 0<a)
    (I : Planes.FieldImage enc s d H k a hb (fun j i => X i j)) :
    Slice.PartialOutput enc s d 0 (2^H) k (TailRows.last a H+1)
      (TailRows.last a H*2^H+TailRows.valid a H) (expand X) := by
  intro i j l hl live
  rw [extent ha] at live
  let pos : Fin a := ⟨j.val*2^H+l.val,live⟩
  have eq : pos.val/2^H=j.val ∧ pos.val%2^H=l.val := by
    change (j.val*2^H+l.val)/2^H=_ ∧ (j.val*2^H+l.val)%2^H=_
    rw [Nat.mul_comm j.val,Nat.mul_add_div (Nat.two_pow_pos _),Nat.mul_add_mod,
      Nat.div_eq_of_lt hl,Nat.add_zero,Nat.mod_eq_of_lt hl]
    exact ⟨rfl,rfl⟩
  have old := I i pos
  have lane : (⟨pos.val%2^H,(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le hb⟩ : Fin b)=l :=
    Fin.ext eq.2
  rw [Nat.zero_add,expand,dite_eq_left live]
  rw [eq.1,lane,Rect.slot,Planes.Z,TailRows.parts_last ha] at old
  convert old using 2
  ring

theorem mask_exec (A : Planes.Args s buf d tile q H a k)
    (R : Planes.Room b q buf d tile H a k) (ha : 0<a)
    (I : Planes.FieldImage enc s d H k a R.lanes (fun j i => X i j)) :
    ∃ t steps, Exec (TailRows.cold enc) s steps t ∧ steps≤15+(13+6*q)*k ∧
      WMI.PivotCache.Gather.Outside s t d (k*(Rows.parts a (2^H)*q)) ∧
      Full enc t d H X := by
  obtain ⟨t,steps,exec,cost,out⟩ := TailRows.cold_exec (e:=enc) A R
  obtain ⟨_,frame,valid⟩ := out.resolve_left (fun e => ha.ne' e.1)
  have bound : d+k*Rows.stride a q (2^H)≤2^b := by
    have r := R.fitDst
    have mul := Nat.mul_le_mul_right (Rows.stride a q (2^H)) (Rect.cover k _ (Nat.two_pow_pos H))
    change d+(Rows.parts k (2^H)*2^H+1)*Rows.stride a q (2^H)+q≤2^b at r
    rw [Nat.succ_mul] at r;omega
  refine ⟨_,_,exec,cost,?_,?_⟩
  · intro z hz
    change z.val<d ∨ d+k*Rows.stride a q (2^H)≤z.val at hz
    apply frame
    intro j hj
    have lo := Nat.mul_le_mul_right (Rows.stride a q (2^H)) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at lo
    have last : TailRows.last a H*q+q=Rows.stride a q (2^H) := by
      rw [Rows.stride,TailRows.parts_last ha,Nat.succ_mul]
    omega
  · rw [Rows.stride,TailRows.parts_last ha] at bound valid frame
    have pad := Slice.interpret_tail (partial_image ha I) valid frame bound
    have eq : Slice.zeroAfter 0 (TailRows.last a H*2^H+TailRows.valid a H) (expand X) = expand X := by
      funext i j
      rw [Slice.zeroAfter,extent ha,Nat.zero_add]
      split
      · rfl
      · rename_i h
        rw [expand,dite_eq_right h]
    rw [eq] at pad
    rw [Full,TailRows.parts_last ha]
    exact pad

end WMI.Search.Gather.Tall
