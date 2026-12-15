import WMI.SearchPriceSupply

/-! The two numerical kernels at a depth of the actual trial, billed
with the same raw segment sizes as the compact packet builders. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.Packed.Tile Finset
noncomputable section
variable {r n b h L k : ℕ} {η : ℝ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

theorem numerical_layer_tiled (G : Grid b) (mono : Monotone G.cut)
    (pos : ℕ → ℕ) (pm : Monotone pos) (side : Bool)
    (f : Frozen) (xs : List Token) (t j p d U : ℕ) (cut : f.cut=G.cut j)
    (pass : Track A.q.graph f (supply A) (G.cut (j+2^t)) t U xs)
    (span : pos (G.cut (j+2^t))-pos (G.cut j) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (hr : 0<r) (hn : r≤n) (hh : 0<h) (le : h≤r)
    (hη : 0≤η) (lanes : 0<L) (laneCap : (L:ℝ)≤4*Real.sqrt r)
    (innerCap : (k:ℝ)≤2*Real.sqrt r) (aspect : L=1 ∨ r*r≤n) :
    let ys := callsAt (normal r n h) (plan G t j p) f xs d
    (∑ i : Fin ys.length, numeric side (CallSize pos) L k η ys[i.val]) ≤
      (r:ℝ)^η * (84*(n:ℝ)*Real.sqrt r*Real.sqrt h/L) := by
  intro ys
  have W : n≤n+2*r := by omega
  have R : (∑ i∈range ys.length, coord ys (Call.rows side) i) ≤ if side then n+2*r else r := by
    rw [coord_sum]
    refine (rows_level (i:=side) G mono (closed_supply A) t j p d U xs _ cut pass).trans ?_
    refine (band_supply side actual A.q.graph.rank _ _).trans ?_
    cases side <;> simp [W]
  have C : (∑ i∈range ys.length, coord ys (CallSize pos) i) ≤ if side then r else n+2*r := by
    rw [coord_sum]
    exact (level_spans G mono pos pm f xs _ t j p d cut).trans span
  rw [layer_exact (side:=side) (L:=L) (k:=k) (η:=η) _ _ _ _ (CallSize pos) W R C]
  refine (capped_envelope _ hr (hn.trans W) hh le hη lanes laneCap innerCap ?_).trans ?_
  · exact aspect.imp id (fun v => v.trans W)
  · have NP : ((n+2*r:ℕ):ℝ) ≤ 3*(n:ℝ) := by
      push_cast
      linarith [show (r:ℝ)≤n by exact_mod_cast hn]
    have P := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left NP (by norm_num : (0:ℝ)≤28))
        (Real.sqrt_nonneg (r:ℝ))) (Real.sqrt_nonneg (h:ℝ)))
      (show (0:ℝ)≤L by positivity)
    have E : 28 * (3 * (n:ℝ))*Real.sqrt r*Real.sqrt h = 84*n*Real.sqrt r*Real.sqrt h := by ring
    rw [E] at P
    exact mul_le_mul_of_nonneg_left P (by positivity)

end
end WMI.Search.Build
