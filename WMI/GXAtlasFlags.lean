import WMI.GXAtlasTags

/-!
# Exact start, terminal, distance and lane fields

The result is the `Slots` precondition of the packed restart. Distance
and packet addresses use the same physical segmentation as the row
program, and the slots are in alternating logical endpoint order.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM WMI.GX.Net.Priority Lane.Stream

variable {E K : Type} [Field K] {r b p : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {nd : u.q.labels.Nodup} {space : Space u.q.labels.length r b}
variable [DecidableEq E] {s : State b}

theorem flags (u : Stage c E E) (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b)
    (nrm : u.NormalTags) (v : V E r) :
    let g := Stage.book u nd space
    let bit := flag u.q.labels.length (g.pos v).1.2 (u.p.tag v.2)
    (if (g.pos v).1.1 then 0 else bit) = (if Starts u.state v then 1 else 0) ∧
    (if (g.pos v).1.1 then bit else 0) = (if Ends u.state v then 1 else 0) := by
  intro g bit
  unfold bit flag
  simp only [pos_side,basic_iff]
  have left : (g.side false).basic = u.state.b₀ := u.q.grid.left
  have right : (g.side true).basic = u.state.b₁ := u.q.grid.right
  rcases v with ⟨x,j|k⟩
  · have := nrm.1 j
    cases x <;> simp [Starts,Ends,this.not_ge]
  · have ge := Nat.le_add_right u.q.labels.length k.val
    cases x <;> simp [Starts,Ends,nrm.2,ge,left,right]

theorem endpoint (nrm : u.NormalTags)
    (image : Filled s (tags (Stage.book u nd space) u.p) p u.q.labels.length
      (Lane.planes r) space.dist) (v : V E r) :
    Slot (Stage.book u nd space) u.state s (cell p v.1 (u.p.tag v.2)) v := by
  let g := Stage.book u nd space
  have cellEq : cell p v.1 (u.p.tag v.2) = cell p (g.pos v).1.1 (u.p.tag v.2) := by
    rw [pos_side]
  have h := live (g:=g) image v
  obtain ⟨start,final⟩ := flags u nd space nrm v
  have haddr : loc (g.space.dist (g.pos v).1) (Lane.planes r) b (g.pos v).2 < 2^b :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (g.directory.fits v)
  have limit : (g.pos v).2%b < 2^b := (Nat.mod_lt _ space.positive).trans Nat.lt_two_pow_self
  rw [cellEq]
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.addr,word_exact haddr];rfl
  · rw [h.lane,word_exact limit];rfl
  · exact h.left.trans (congrArg (word b) start)
  · exact h.right.trans (congrArg (word b) final)

theorem directory (aligned : Edit.Aligned u.p u.q.labels)
    (image : Filled s (tags (Stage.book u nd space) u.p) p u.q.labels.length
      (Lane.planes r) space.dist) :
    Slots (Stage.book u nd space) u.state s p (ordered u.p u.q.labels) := by
  intro i v hv
  have hloc := aligned.loc hv
  rw [←hloc,show p+4*Edit.recordId v.1 (u.p.tag v.2) = cell p v.1 (u.p.tag v.2) by
    unfold cell Edit.recordId;omega]
  exact endpoint aligned.normal image v

end WMI.GX.Net.Physical.Book.Link.Build.Atlas
