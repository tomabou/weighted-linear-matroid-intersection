import WMI.PackedLayer
import WMI.PackedCoefficients

/-!
# Semantic effects of generated tensor layers on contiguous slabs
This is the bridge between the emitted layer's exact linear transformations
and the recursive rank-table identity. Child order is a runtime node index
multiplied by the fixed recursion rank, plus the fixed child digit.
-/
namespace WMI.Packed.Apply
open WMI.Packed.Tape WMI.Packed.Form WMI.Packed.Layer WMI.Packed.Tensor WMI.Packed.Coeff

variable {F : Type} [CommSemiring F] {m q i j k r d e addr scratch : ℕ}
variable (R : Recipe F i j k r) (code : F ≃ Fin q)
variable {A : Values F m} {gs : List (Gate m)}

def Slab (s : Values F m) (addr N n : ℕ) (x : ℕ → ℕ → F) : Prop :=
  ∀ a < N, ∀ b < n, At s (addr+a*n+b) (x a b)

omit [CommSemiring F] in
theorem Slab.frame {s t : Values F m} {N n addr : ℕ} {x : ℕ → ℕ → F}
    (h : Slab s addr N n x) (hf : ∀ z : Fin m, addr ≤ z.val → z.val < addr+N*n → t z = s z) :
    Slab t addr N n x := by
  intro a ha b hb z hz
  have hk := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at hk
  exact (hf z (by omega) (by omega)).trans (h a ha b hb z hz)

private theorem parentIndex (hr : 0 < r) {a d : ℕ} (ha : a < r^(d+1)) :
    a/r < r^d := (Nat.div_lt_iff_lt_mul hr).2 (by simpa [Nat.pow_succ] using ha)

private theorem index (a r n addr : ℕ) :
    addr+a/r*(r*n)+(a%r)*n = addr+a*n := by
  rw [Nat.add_assoc,← Nat.mul_assoc,← Nat.add_mul,Nat.mul_comm (a/r) r,Nat.div_add_mod]

theorem left (hr : 0 < r) (X : ℕ → ℕ → F)
    (H : Effect A gs (Coeff.table code (leftMatrix R)) (r^d) ((i*k)^e) addr scratch
      (decode code) (fun t s u => X t (s*(i*k)^e+u.val))) :
    Slab (exec gs A) addr (r^(d+1)) ((i*k)^e)
      (fun node => Digits.left R e ⟨node%r,Nat.mod_lt _ hr⟩ (X (node/r))) := by
  intro a ha u hu
  let l : Fin r := ⟨a%r,Nat.mod_lt _ hr⟩
  let v : Fin ((i*k)^e) := ⟨u,hu⟩
  have hh := H.2 (a/r) (parentIndex hr ha) (Fin.cast (table_length code _).symm l) v
  rw [left_correct] at hh
  simp only [table_length,Fin.val_cast] at hh
  change At (exec gs A) (addr+a/r*(r*((i*k)^e))+(a%r)*((i*k)^e)+u)
    (Digits.left R e l (X (a/r)) u) at hh
  rwa [index _ _ _ _] at hh

theorem right (hr : 0 < r) (X : ℕ → ℕ → F)
    (H : Effect A gs (Coeff.table code (rightMatrix R)) (r^d) ((k*j)^e) addr scratch
      (decode code) (fun t s u => X t (s*(k*j)^e+u.val))) :
    Slab (exec gs A) addr (r^(d+1)) ((k*j)^e)
      (fun node => Digits.right R e ⟨node%r,Nat.mod_lt _ hr⟩ (X (node/r))) := by
  intro a ha u hu
  let l : Fin r := ⟨a%r,Nat.mod_lt _ hr⟩
  let v : Fin ((k*j)^e) := ⟨u,hu⟩
  have hh := H.2 (a/r) (parentIndex hr ha) (Fin.cast (table_length code _).symm l) v
  rw [right_correct] at hh
  simp only [table_length,Fin.val_cast] at hh
  change At (exec gs A) (addr+a/r*(r*((k*j)^e))+(a%r)*((k*j)^e)+u)
    (Digits.right R e l (X (a/r)) u) at hh
  rwa [index _ _ _ _] at hh

theorem out (X : ℕ → ℕ → F)
    (H : Effect A gs (Coeff.table code (outMatrix R)) (r^d) ((i*j)^e) addr scratch
      (decode code) (fun t s u => if hs : s<r then X (t*r+(⟨s,hs⟩ : Fin r).val) u.val else 0)) :
    Slab (exec gs A) addr (r^d) ((i*j)^(e+1))
      (fun node => Digits.out R e (fun l => X (node*r+l.val))) := by
  intro a ha u hu
  let w := (i*j)^e
  have hw : 0 < w := by
    rw [Nat.pow_succ,Nat.mul_comm] at hu
    exact Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu)
  have hz : u/w < i*j := (Nat.div_lt_iff_lt_mul hw).2 (by
    simpa [Nat.pow_succ,Nat.mul_comm] using hu)
  let z : Fin (i*j) := ⟨u/w,hz⟩
  let v : Fin w := ⟨u%w,Nat.mod_lt _ hw⟩
  have hh := H.2 a ha (Fin.cast (table_length code _).symm z) v
  rw [out_correct R code e z (fun l => X (a*r+l.val)) v] at hh
  simp only [table_length,Fin.val_cast] at hh
  have hm : z.val*w+v.val = u := by
    change u/w*w+u%w = u
    rw [Nat.mul_comm (u/w),Nat.div_add_mod]
  change At (exec gs A) (addr+a*((i*j)*w)+z.val*w+v.val)
    (Digits.out R e (fun l => X (a*r+l.val)) (z.val*w+v.val)) at hh
  rw [Nat.add_assoc (addr+a*((i*j)*w)),hm] at hh
  rw [Nat.pow_succ']
  exact hh

end WMI.Packed.Apply

