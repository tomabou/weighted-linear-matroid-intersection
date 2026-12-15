import WMI.SearchStackLoop

/-!
# Converting the successful stack in place to physical pivot addresses

Each four-label block is one left exchange followed by one right
exchange. The inverse arrays are frozen before this pass, and contain
the physical slot (basic in [0,r), free in [r,r+n)). Right exchanges
read target first. Thus both output pairs use the *same* numerical
pivot convention: leaving basis index, entering free index.
-/
namespace WMI.Search.Parser
open WMI.RAM WMI.GX

variable {b r n u h l k : ℕ} {s t : State b} {F : Type}

structure Bank (s : State b) (h u : ℕ) (basis : Fin r → ℕ) (free : F → ℕ)
    (σ : F ≃ Fin n) : Prop where
  low : h+(r+n) ≤ u
  bnd : ∀ i, basis i < r+n
  fnd : ∀ j, free j < r+n
  back : ∀ i, s.mem (word b (h+basis i)) = word b i.val
  pull : ∀ j, s.mem (word b (h+free j)) = word b (r+(σ j).val)

variable {B : Fin r → ℕ} {G : F → ℕ} {σ : F ≃ Fin n}

theorem Bank.shift (g : Bank s h u B G σ) (hu : u < 2^b)
    (fr : ∀ z : Word b, z.val < u → t.mem z = s.mem z)
    (hk : u ≤ k) : Bank t h k B G σ := by
  have eq (x : ℕ) (hx : x < r+n) : t.mem (word b (h+x)) = s.mem (word b (h+x)) := by
    have := g.low
    apply fr
    rw [word_exact (by omega)]
    omega
  refine ⟨g.low.trans hk,g.bnd,g.fnd,?_,?_⟩
  · intro i;rw [eq _ (g.bnd i),g.back]
  · intro j;rw [eq _ (g.fnd j),g.pull]

theorem Bank.of_labels {a : ℕ} {p : Fin r ⊕ Fin n ≃ Fin (r+n)}
    (q : PivotCache.Labels.Image s a h p) (hu : h+(r+n) ≤ u)
    (hb : ∀ i, (p (.inl i)).val = B i) (hf : ∀ j, (p (.inr (σ j))).val = G j) :
    Bank s h u B G σ := by
  refine ⟨hu,fun i => (hb i) ▸ (p (.inl i)).isLt,fun j => (hf j) ▸ (p (.inr (σ j))).isLt,
    fun i => ?_,fun j => ?_⟩
  · rw [←hb];exact q.inv (.inl i)
  · rw [←hf];exact q.inv (.inr (σ j))

def Cells (s : State b) (u w x y z : ℕ) : Prop :=
  s.mem (word b u) = word b w ∧ s.mem (word b (u+1)) = word b x ∧
  s.mem (word b (u+2)) = word b y ∧ s.mem (word b (u+3)) = word b z

def store4 (s : State b) (u w x y z : ℕ) : State b :=
  (((s.write (word b u) (word b w)).write (word b (u+1)) (word b x)).write
    (word b (u+2)) (word b y)).write (word b (u+3)) (word b z)

theorem stored {w x y z : ℕ} (h : u+4 ≤ 2^b)
    (eq : t.mem = (store4 s u w x y z).mem) :
    Cells t u w x y z ∧ Frame s t u 4 := by
  have ne (j k : ℕ) (hj : j < 2^b) (hk : k < 2^b) (hne : j ≠ k) : word b j ≠ word b k := by
    intro he
    have := congrArg Fin.val he
    rw [word_exact hj,word_exact hk] at this
    contradiction
  constructor
  · unfold Cells
    rw [eq,store4]
    repeat' first | constructor | rw [State.write_eq] |
      rw [State.write_ne _ _ (ne _ _ (by omega) (by omega) (by omega))]
  · intro z hz
    have neq (j : ℕ) (hlo : u ≤ j) (hhi : j < u+4) : z ≠ word b j := by
      rintro rfl
      rw [word_exact (by omega)] at hz
      omega
    rw [eq,store4]
    repeat' rw [State.write_ne _ _ (neq _ (by omega) (by omega))]

structure Moving (s : State b) (u l h r k : ℕ) : Prop where
  ptr : s.reg 162 = word b u
  todo : s.reg 164 = word b k
  one : s.reg 166 = word b 1
  lhs : s.reg 178 = word b l
  rhs : s.reg 179 = word b h
  rows : s.reg 102 = word b r

def decode : List Op :=
  [.alu .add 167 162 166,.alu .add 168 167 166,.alu .add 169 168 166,
   .load 171 162,.alu .add 171 178 171,.load 171 171,
   .load 172 167,.alu .add 172 178 172,.load 172 172,.alu .sub 172 172 102,
   .load 173 169,.alu .add 173 179 173,.load 173 173,
   .load 174 168,.alu .add 174 179 174,.load 174 174,.alu .sub 174 174 102,
   .store 162 171,.store 167 172,.store 168 173,.store 169 174,
   .alu .add 162 169 166,.lit 176 4,.alu .sub 164 164 176]

variable {F₀ F₁ : Type} {B₀ B₁ : Fin r → ℕ} {G₀ : F₀ → ℕ} {G₁ : F₁ → ℕ}
variable {σ₀ : F₀ ≃ Fin n} {σ₁ : F₁ ≃ Fin n}

theorem decoded (g : Moving s u l h r (k+4))
    (L : Bank s l u B₀ G₀ σ₀) (R : Bank s h u B₁ G₁ σ₁)
    (i j : Fin r) (x : F₀) (y : F₁)
    (data : Cells s u (B₀ i) (G₀ x) (G₁ y) (B₁ j))
    (space : u+(k+4) < 2^b) :
    let t := execute decode s
    Moving t (u+4) l h r k ∧
      Cells t u i.val (σ₀ x).val j.val (σ₁ y).val ∧ Frame s t u 4 := by
  intro t
  have a : t.reg 167 = word b (u+1) := by
    change Bin.eval .add (s.reg 162) (s.reg 166) = _
    rw [g.ptr,g.one,add]
  have c : t.reg 168 = word b (u+2) := by
    change Bin.eval .add (t.reg 167) (s.reg 166) = _
    rw [a,g.one,add]
  have d : t.reg 169 = word b (u+3) := by
    change Bin.eval .add (t.reg 168) (s.reg 166) = _
    rw [c,g.one,add]
  have hi : t.reg 171 = word b i.val := by
    change s.mem (Bin.eval .add (s.reg 178) (s.mem (s.reg 162))) = _
    rw [g.lhs,g.ptr,data.1,add,L.back]
  have hj : t.reg 173 = word b j.val := by
    change s.mem (Bin.eval .add (s.reg 179) (s.mem (t.reg 169))) = _
    rw [g.rhs,d,data.2.2.2,add,R.back]
  have hn := L.low
  have hx : t.reg 172 = word b (σ₀ x).val := by
    change Bin.eval .sub (s.mem (Bin.eval .add (s.reg 178) (s.mem (t.reg 167)))) (s.reg 102) = _
    rw [g.lhs,a,g.rows,data.2.1,add,L.pull,sub (by omega) (by omega),Nat.add_sub_cancel_left]
  have hy : t.reg 174 = word b (σ₁ y).val := by
    change Bin.eval .sub (s.mem (Bin.eval .add (s.reg 179) (s.mem (t.reg 168)))) (s.reg 102) = _
    rw [g.rhs,c,g.rows,data.2.2.1,add,R.pull,sub (by omega) (by omega),Nat.add_sub_cancel_left]
  refine ⟨⟨?_,?_,g.one,g.lhs,g.rhs,g.rows⟩,stored (by omega) ?_⟩
  · change Bin.eval .add (t.reg 169) (s.reg 166) = _
    rw [d,g.one,add]
  · change Bin.eval .sub (s.reg 164) (word b 4) = _
    rw [g.todo,sub (by omega) (by omega),Nat.add_sub_cancel]
  · change ((((s.write (s.reg 162) (t.reg 171)).write (t.reg 167) (t.reg 172)).write
      (t.reg 168) (t.reg 173)).write (t.reg 169) (t.reg 174)).mem = _
    rw [g.ptr,a,c,d,hi,hx,hj,hy]; rfl

end WMI.Search.Parser

