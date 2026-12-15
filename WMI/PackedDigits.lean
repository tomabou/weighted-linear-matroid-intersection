import WMI.PackedTensor

/-!
# Digit-major contiguous layout and a level-wise tensor algorithm

At each node the first row digit and first column digit select a whole
contiguous suffix vector. Equivalent digit coordinates are related to the
source matrices, not assumed as a loading convention. Node prefixes are
enumerated in increasing radix-r order; reversing direction changes only
which layers are visited, not the order or identity of the nodes.
-/
namespace WMI.Packed.Digits
open Tensor Tensor.Recipe
variable {F : Type} [CommSemiring F] {i j k r : ℕ}

/-- Finite Morton-style digit numbering for a rectangular pair. -/
def addr (a c : ℕ) : (n : ℕ) → Fin (a^n) × Fin (c^n) ≃ Fin ((a*c)^n)
  | 0 => finProdFinEquiv
  | n+1 => (((tile a n).symm.prodCongr (tile c n).symm).trans
      (Equiv.prodProdProdComm _ _ _ _)).trans
      ((finProdFinEquiv.prodCongr (addr a c n)).trans (tile (a*c) n))

@[simp] theorem addr_tile (a c n : ℕ) (x : Fin a × Fin c)
    (y : Fin (a^n) × Fin (c^n)) :
    addr a c (n+1) (tile a n (x.1,y.1),tile c n (x.2,y.2)) =
      tile (a*c) n (finProdFinEquiv x, addr a c n y) := by
  simp [addr,Equiv.prodProdProdComm]

@[simp] theorem tile_val (a n : ℕ) (x : Fin a) (y : Fin (a^n)) :
    (tile a n (x,y)).val = x.val*a^n+y.val := by
  change y.val+a^n*x.val = _
  rw [Nat.add_comm,Nat.mul_comm (a^n)]

/-- Matrix entries live at their digit address in an arbitrary total
memory view. No restriction is imposed on unoccupied memory. -/
def Holds {a c n : ℕ} (M : Mat F a c n) (s : ℕ → F) : Prop :=
  ∀ (x : Fin (a^n)) (y : Fin (c^n)), s (addr a c n (x,y)).val = M x y

variable (R : Recipe F i j k r)

/-- One output coefficient vector of the left/right map draws the same
offset from each of a fixed number of contiguous source vectors. -/
def left (n : ℕ) (l : Fin r) (A : ℕ → F) (u : ℕ) : F :=
  ∑ x, R.a l x * A ((finProdFinEquiv x).val*(i*k)^n+u)

def right (n : ℕ) (l : Fin r) (B : ℕ → F) (u : ℕ) : F :=
  ∑ x, R.b l x * B ((finProdFinEquiv x).val*(k*j)^n+u)

private theorem left_holds {n : ℕ} {A : Mat F i k (n+1)} {a : ℕ → F}
    (h : Holds A a) (l : Fin r) : Holds (R.left n l A) (left R n l a) := by
  intro x y
  unfold left Recipe.left
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [← tile_val,← addr_tile]
  rw [h]

private theorem right_holds {n : ℕ} {B : Mat F k j (n+1)} {b : ℕ → F}
    (h : Holds B b) (l : Fin r) : Holds (R.right n l B) (right R n l b) := by
  intro x y
  unfold right Recipe.right
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [← tile_val,← addr_tile]
  rw [h]

/-- Decode a leading output digit and its suffix offset. Division here
denotes the specification, not a RAM instruction: the emitting loops
iterate the leading digits outside the suffix streams. -/
def out (n : ℕ) (C : Fin r → ℕ → F) (u : ℕ) : F :=
  if h : u / (i*j)^n < i*j then
    ∑ l, R.c l (finProdFinEquiv.symm ⟨_,h⟩) * C l (u % (i*j)^n)
  else 0

theorem out_cell {n : ℕ} (C : Fin r → ℕ → F) (z : Fin i × Fin j)
    (y : Fin ((i*j)^n)) :
    out R n C ((finProdFinEquiv z).val*(i*j)^n+y.val) =
      ∑ l, R.c l z * C l y.val := by
  have hp : 0 < (i*j)^n := Nat.zero_lt_of_lt y.isLt
  rw [out,Nat.mul_comm (finProdFinEquiv z).val,Nat.mul_add_div hp,Nat.div_eq_of_lt y.isLt,Nat.add_zero]
  rw [dite_eq_left (finProdFinEquiv z).isLt,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt]
  change ∑ l, R.c l (finProdFinEquiv.symm (finProdFinEquiv z)) * C l y.val = _
  rw [Equiv.symm_apply_apply]

private theorem out_holds {n : ℕ} {C : Fin r → Mat F i j n} {c : Fin r → ℕ → F}
    (h : ∀ l, Holds (C l) (c l)) : Holds (R.out n C) (out R n c) := by
  intro x y
  obtain ⟨⟨x,u⟩,rfl⟩ := (tile i n).surjective x
  obtain ⟨⟨y,v⟩,rfl⟩ := (tile j n).surjective y
  rw [addr_tile i j n (x,y) (u,v),tile_val,out_cell]
  simp only [Recipe.out,Matrix.of_apply,Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [h]

def mulVec : (n : ℕ) → (ℕ → F) → (ℕ → F) → ℕ → F
  | 0, A, B, _ => A 0 * B 0
  | n+1, A, B, u => out R n (fun l => mulVec n (left R n l A) (right R n l B)) u

/-- The explicit flattening implements the exact rank-table product. -/
theorem mulVec_holds {n : ℕ} {A : Mat F i k n} {B : Mat F k j n} {a b : ℕ → F}
    (ha : Holds A a) (hb : Holds B b) : Holds (R.product n A B) (mulVec R n a b) := by
  induction n generalizing a b with
  | zero =>
    intro x y
    have ha0 := ha 0 0
    have hb0 := hb 0 0
    simp only [addr] at ha0 hb0
    change a 0 = A 0 0 at ha0
    change b 0 = B 0 0 at hb0
    change a 0*b 0 = A 0 0*B 0 0
    rw [ha0,hb0]
  | succ n ih =>
    exact out_holds R fun l => ih (left_holds R ha l) (right_holds R hb l)

theorem mulVec_correct {n : ℕ} {A : Mat F i k n} {B : Mat F k j n} {a b : ℕ → F}
    (ha : Holds A a) (hb : Holds B b) : Holds (A*B) (mulVec R n a b) := by
  rw [← R.correct]
  exact mulVec_holds R ha hb

/-- Encoding of all down-sweep operand matrices. Computing one layer at a
time reads node j and writes its children at positions j*r+l. -/
def descend (hr : 0 < r) (h : ℕ) (a b : ℕ → F) : ℕ → ℕ → (ℕ → F) × (ℕ → F)
  | 0, _ => (a,b)
  | d+1, node =>
    let p := descend hr h a b d (node/r)
    let l : Fin r := ⟨node%r,Nat.mod_lt _ hr⟩
    (left R (h-(d+1)) l p.1, right R (h-(d+1)) l p.2)

theorem descend_child (hr : 0 < r) (h d j : ℕ) (a b : ℕ → F) (l : Fin r) :
    descend R hr h a b (d+1) (j*r+l.val) =
      let p := descend R hr h a b d j
      (left R (h-(d+1)) l p.1, right R (h-(d+1)) l p.2) := by
  have hd : (j*r+l.val)/r = j := by
    rw [Nat.mul_comm j,Nat.mul_add_div hr,Nat.div_eq_of_lt l.isLt,Nat.add_zero]
  have hm : (⟨(j*r+l.val)%r,Nat.mod_lt _ hr⟩ : Fin r) = l := by
    apply Fin.ext
    change (j*r+l.val)%r = l.val
    rw [Nat.mul_comm j,Nat.mul_add_mod,Nat.mod_eq_of_lt l.isLt]
  rw [descend,hd,hm]

/-- Encoding of the leaf operation and successive layers of the
up-sweep. All child products are already in the previous stored layer. -/
def ascend (hr : 0 < r) (h : ℕ) (a b : ℕ → F) : ℕ → ℕ → ℕ → F
  | 0, node, _ =>
    let p := descend R hr h a b h node
    p.1 0 * p.2 0
  | e+1, node, u => out R e (fun l => ascend hr h a b e (node*r+l.val)) u

theorem ascend_invariant (hr : 0 < r) (h : ℕ) (a b : ℕ → F) {d e : ℕ}
    (hde : d+e = h) (j : ℕ) :
    ascend R hr h a b e j =
      let p := descend R hr h a b d j
      mulVec R e p.1 p.2 := by
  induction e generalizing d j with
  | zero =>
    have hd : d = h := by omega
    subst d
    rfl
  | succ e ih =>
    funext x
    rw [ascend,mulVec]
    congr 1
    funext l
    rw [ih (d:=d+1) (by omega),descend_child]
    have hh : h-(d+1) = e := by omega
    rw [hh]

/-- After the final up-step, node zero contains the real rectangular
product, with no arithmetic-circuit existential in this identity. -/
theorem complete (hr : 0 < r) {h : ℕ} {A : Mat F i k h} {B : Mat F k j h} {a b : ℕ → F}
    (ha : Holds A a) (hb : Holds B b) :
    Holds (A*B) (ascend R hr h a b h 0) := by
  rw [ascend_invariant R hr h a b (d:=0) (e:=h) (Nat.zero_add h) 0]
  exact mulVec_correct R ha hb

end WMI.Packed.Digits

