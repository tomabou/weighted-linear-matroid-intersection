import WMI.GXPlatePair
import WMI.GXPlateInput

/-!
# Mate descriptor inputs come from the post-edit key tape

Coordinate addresses are only read through the permanent tag. Original
weight cells and both signed prices are re-used, including negative
prices encoded modulo the machine width.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate.Pair
open WMI.RAM Rank Ink WMI.Contract WMI.Cost WMI.Cost.Trace
open WMI.GX.Net.Priority WMI.Search WMI.PivotCache

variable {E K : Type} [Field K] [DecidableEq E] {r b q D a p msk z w j x t y : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s : State b} {F : Bool → ℕ} {side : Bool}
variable {es : List Event} {f : V E r → Bool}
variable {nd : u.q.labels.Nodup} {space : Space u.q.labels.length r b}

def Raw (u : Stage c E E) (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b)
    (es : List Event) (s : State b) (a t y : ℕ) (side : Bool) :=
  let G := u.book nd space
  ∀ j, Cells s a t y (u.p.tag (.inl j)) side
    (G.directory.addr (Mate.dst j side)) (G.directory.lane (Mate.dst j side))
    (costAt u es false (.inl j)) (costAt u es true (.inl j)) (c.w j)

theorem raw (R : Base u s a D es f F) (values : ∀ j, s.mem (word b (y+u.p.tag (.inl j))) = Signed.enc b (c.w j))
    (slots : Slots (u.book nd space) u.state s t (Link.ordered u.p u.q.labels))
    (side : Bool) : Raw u nd space es s a t y side := by
  intro j
  have hv := R.align.exists_at u.q.hl (Mate.dst j side)
  have mark := slots _ _ hv
  have atCell : t+4*Edit.recordId (Mate.dst (r:=r) j side).1 (u.p.tag (Mate.dst j side).2) =
      Atlas.cell t (!side) (u.p.tag (.inl j)) := by
    unfold Mate.dst Edit.recordId Atlas.cell
    simp only
    omega
  rw [atCell] at mark
  refine ⟨mark.address,mark.index,?_,R.price false (.inl j),
    R.price true (.inl j)⟩
  exact values j

def Printed (u : Stage c E E) (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b)
    (es : List Event) (side : Bool) (i : ℕ) (s : State b) :=
  let G := u.book nd space
  let tag := tagAt G u.p (target side) i
  s.reg 43 = word b (decide (tag<u.q.labels.length)).toNat ∧
    ∀ j, tag = u.p.tag (.inl j) →
      Live s side (G.directory.addr (Mate.dst j side)) (G.directory.lane (Mate.dst j side))
        (costAt u es false (.inl j)) (costAt u es true (.inl j)) (c.w j)

theorem print (R : Base u s a D es f F) (values : ∀ j, s.mem (word b (y+u.p.tag (.inl j))) = Signed.enc b (c.w j))
    (slots : Slots (u.book nd space) u.state s t (Link.ordered u.p u.q.labels))
    (args : Args s a t y u.q.labels.length side)
    (afterData : D ≤ p)
    (endSlots : t+8*(u.q.labels.length+r) ≤ p)
    (endWt : y+u.q.labels.length ≤ p)
    (cur : Cursor s (Atlas.forward F r (target side)) p z w
      (extent u.q.labels.length r (target side)))
    (room : p + 10*extent u.q.labels.length r (target side) < 2^b) :
    let M := extent u.q.labels.length r (target side)
    ∃ y l, Exec program s l y ∧ l ≤ fee 13 M ∧ Preserves s y p M ∧
      Records layout y p M (Printed u nd space es side) := by
  intro M
  have src := R.stream nd space (target side)
  have hn := (R.inputs nd space side).2.2.2
  apply populate (c:=block read) (f:=Atlas.forward F r (target side))
    (z:=z) (w:=w) _ (by decide) (by decide) rfl (by decide) room cur
  intro l lt v pre pos
  have now := src.keep (t:=v) R.limit (fun x hx => pre.mem x (by omega))
  have label := now.read l lt
  have key := now.price l lt
  have info := args.keep pre
  refine ⟨_,_,block_exec read v,le_rfl,rfl,flag info pos.ptr label hn (by omega),?_⟩
  intro j hj
  rw [hj] at key label
  have := R.align.normal.1 j
  exact access info pos.one pos.ptr label ((raw R values slots side j).keep pre
    (by omega) (by omega) (by omega) (by omega))

end WMI.GX.Net.Physical.Book.Link.Build.Plate.Pair
