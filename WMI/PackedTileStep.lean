import WMI.PackedTileCarry

/-! One instruction-level tiled prefix step under the native shape/space
contract and the same per-tile accelerated kernel. The universal result
invariant holds independently for every well-formed input lane. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {F : Type} [Field F] {b q p k w U V C tmp tile lease i j h a d c u D arch : ℕ}
variable {entry s t : State b} {enc : F ≃ Fin q} {inner : Cmd} {α time : ℝ}

def Exact (e : F ≃ Fin q) (entry s : State b) (U V C : ℕ) (progress : ℕ → ℕ → ℕ)
    (p k w : ℕ) := ∀ l : Fin b, ∀ A : Matrix (Fin p) (Fin k) F, ∀ B : Matrix (Fin k) (Fin w) F,
      Call.RowsAt e entry l U (k*q) A → Call.RowsAt e entry l V (w*q) B →
      Call.RowsAt e s l C (w*q) (fun r z => productPrefix A B (progress r.val z.val) r z)

omit [Field F] in
private theorem left_sub (R : i+a≤p) (H : h+d≤k) {l : Fin b}
    {A : Matrix (Fin p) (Fin k) F} (I : Call.RowsAt enc s l U (k*q) A) :
    Call.RowsAt enc s l (lhs U i h k q) (k*q) (leftTile A R H) := by
  intro x y z
  have J := I (subIndex R x) (subIndex H y) z
  have eq : lhs U i h k q+x.val*(k*q)+y.val*q =
      U+(subIndex R x).val*(k*q)+(subIndex H y).val*q := by
    unfold lhs subIndex
    simp only
    ring
  rw [eq]
  exact J

omit [Field F] in
private theorem right_sub (H : h+d≤k) (J : j+c≤w) {l : Fin b}
    {B : Matrix (Fin k) (Fin w) F} (I : Call.RowsAt enc s l V (w*q) B) :
    Call.RowsAt enc s l (rhs V h j w q) (w*q) (rightTile B H J) := by
  intro x y z
  have W := I (subIndex H x) (subIndex J y) z
  have eq : rhs V h j w q+x.val*(w*q)+y.val*q =
      V+(subIndex H x).val*(w*q)+(subIndex J y).val*q := by
    unfold rhs subIndex
    simp only
    ring
  rw [eq]
  exact W

private theorem current_sub (R : i+a≤p) (J : j+c≤w) {l : Fin b}
    {A : Matrix (Fin p) (Fin k) F} {B : Matrix (Fin k) (Fin w) F}
    (I : Call.RowsAt enc s l C (w*q) (fun x y => productPrefix A B
      (prefixDone k i a j c h x.val y.val) x y)) :
    Call.RowsAt enc s l (dest C i j w q) (w*q) (prefixTile A B h R J) := by
  intro x y z
  have K := I (subIndex R x) (subIndex J y) z
  rw [address_tile R J]
  have act : i≤(subIndex R x).val ∧ (subIndex R x).val < i+a ∧
      j≤(subIndex J y).val ∧ (subIndex J y).val < j+c := by
    have hx := x.isLt
    have hy := y.isLt
    unfold subIndex
    simp only
    omega
  simpa only [prefixTile,prefixDone,ite_eq_left act] using K

theorem real_step (high : PanelKernel.High inner) (family : LocalFamily enc inner b u tile lease α time)
    (carry : Carry entry s p k w U V C tmp tile lease arch u D)
    (A : Exact enc entry s U V C (prefixDone k i a j c h) p k w)
    (curr : Current s i j h a d c u)
    (R : WholeRoom b q p k w U V C tmp tile lease)
    (geom : Slice p k w i j h a d c) (ua : a≤u) (uc : c≤u) (ud : d≤depth u) (hu : 0<u)
    (kd : d*q<2^b) (wc : c*q<2^b) (archLo : C+p*w*q≤arch) (archHi : arch≤tmp)
    (text : (accumulateCode enc inner).span<2^b) :
    ∃ t n, Exec (issue enc inner) s n t ∧
      ((n+1:ℕ):ℝ) ≤ time*(u:ℝ)^α + (28+inputTicks q a d c+2+PlaneRect.rectCost q a c:ℕ) ∧
      Kept s t ∧ Carry entry t p k w U V C tmp tile lease arch u D ∧
      Exact enc entry t U V C (prefixDone k i a j c (h+d)) p k w := by
  obtain ⟨t,n,E,K,S,frame,output⟩ := issue_exec high family carry.static curr R geom ua uc ud hu kd wc text
  refine ⟨t,n,E,K,S,carry.regFrame (foot_guarded R geom frame archLo archHi) S,?_⟩
  intro l A₀ B₀ A₁ B₁
  have old := A l A₀ B₀ A₁ B₁
  have left := left_sub geom.rows geom.inner (preserved_left R carry.mem _ _ A₁)
  have right := right_sub geom.inner geom.cols (preserved_right R carry.mem _ _ B₁)
  have acc := current_sub geom.rows geom.cols old
  have sum := output l _ _ _ left right acc
  rw [prefix_grow] at sum
  exact apply_prefix_lane R geom frame old sum

end WMI.Packed.Tile
