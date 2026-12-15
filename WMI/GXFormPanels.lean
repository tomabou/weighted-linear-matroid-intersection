import WMI.GXFormClose

/-!
# Matrix input and exact conversion to activation supports

Each slot in this image is an ordinary field symbol carried by q
presence planes. Rows use the current logical basis and free-slot
enumeration, not the permutation of a previous search. The input
contains neither prices nor decisions of the relaxation procedure.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)

variable {E K : Type} [Field K] {r b q x z i j : ℕ} {s t : State b} {side : Bool}
variable {G : Book E K r b} {codec : WMI.Packed.Codec K} {v : K}

def plane (T : Rack.Layout) (side : Bool) (i j : ℕ) :=
  T.support side + T.stride side*i + j/T.b*T.q

structure Panels (G : Book E K r b) (q x : ℕ) (codec : WMI.Packed.Codec K)
    (s : State b) : Prop where
  code : ∀ u, codec.index u < q
  left : ∀ i : Fin r, ∀ j, ∀ hj : j < G.labels.length,
    WMI.Packed.Enc codec s (word b (plane (rack G q x) false i.val j))
      (lane G.space.positive j) (G.left.grid i G.labels[j])
  right : ∀ i, ∀ hi : i < G.labels.length, ∀ j : Fin r,
    WMI.Packed.Enc codec s (word b (plane (rack G q x) true i j.val))
      (lane G.space.positive j.val) (G.right.grid j G.labels[i])

omit [Field K] in
theorem Fits.range (h : Fits G q x z)
    (hi : i < extent G.labels.length r (roles side))
    (hj : j < extent G.labels.length r (target side)) (hv : codec.index v < q) :
    let T := rack G q x
    let addr := WMI.Packed.slot codec (word b (plane T side i j)) v
    T.supportBase ≤ addr.val ∧ addr.val < G.space.base := by
  intro T addr
  have bound := h.zeros side i hi
  have hm := Nat.mul_le_mul_right q (packet G.space.positive hj)
  rw [Nat.succ_mul] at hm
  have start : T.supportBase ≤ T.support side := Nat.le_add_right _ _
  change T.support side+z+T.stride side*i+_ < _ at bound
  have high : plane T side i j+codec.index v < G.space.base := by
    change T.support side+T.stride side*i+j/b*q+codec.index v < _
    omega
  dsimp only [addr,WMI.Packed.slot]
  rw [Rank.addWord,word_exact (high.trans h.base_lt)]
  refine ⟨?_,high⟩
  unfold plane
  omega

theorem Fits.convert (h : Fits G q x (codec.index 0))
    (hi : i < extent G.labels.length r (roles side))
    (hj : j < extent G.labels.length r (target side))
    (code : ∀ u, codec.index u < q)
    (enc : WMI.Packed.Enc codec s (word b (plane (rack G q x) side i j))
        (lane G.space.positive j) v) :
    let T := rack G q x
    Plate.Encoded s G.space.base codec (T.support side+codec.index 0+T.stride side*i)
      q G.space.positive j v := by
  intro T
  refine ⟨word b (plane T side i j),?_,fun u => (h.range hi hj (code u)).2,enc⟩
  rw [WMI.Packed.slot,Rank.addWord]
  congr 1
  change T.support side+T.stride side*i+j/b*q+codec.index 0=_
  omega

theorem Panels.keep (P : Panels G q x codec s) (h : Fits G q x (codec.index 0))
    (fr : ∀ a, (rack G q x).supportBase ≤ a.val → a.val < G.space.base → t.mem a=s.mem a) :
    Panels G q x codec t := by
  refine ⟨P.code,?_,?_⟩
  · intro i j hj u
    obtain ⟨lo,hi⟩ := h.range (side:=false) i.isLt hj (P.code u)
    unfold WMI.Packed.hit
    rw [fr _ lo hi]
    exact P.left i j hj u
  · intro i hi j u
    obtain ⟨lo,hi'⟩ := h.range (side:=true) hi j.isLt (P.code u)
    unfold WMI.Packed.hit
    rw [fr _ lo hi']
    exact P.right i hi j u

end WMI.GX.Net.Physical.Book.Link.Build.Form
