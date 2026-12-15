import WMI.GXFormSequence

/-! # Assembling all live inputs to the restart command -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream WMI.Search WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)
open WMI.PivotCache.Bank (Controls)
variable {E K : Type} [Field K] [DecidableEq E] {r b q x a y z i D : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s t v : State b} {F : Bool → ℕ} {side : Bool}
variable {es : List Event} {f : V E r → Bool} {codec : WMI.Packed.Codec K}
variable {nd : u.q.labels.Nodup} {S : Space u.q.labels.length r b}

def prepare (q z : ℕ) := Cmd.seq (activate q z) (prep (close q))
def prepareCost (q z b n r : ℕ) := activateCost q z b n r + (code (close q)).length

theorem issue (R : Setup u es a x y f F s)
    (h : Fits (u.book nd S) q x (codec.index 0))
    (P : Panels (u.book nd S) q x codec s)
    (digits : Cost.Radix.baseBits (2*(u.q.labels.length+r))*8 ≤ b) :
    let z := codec.index 0
    let G := u.book nd S
    ∃ t k, Exec (prepare q z) s k t ∧ k ≤ prepareCost q z b u.q.labels.length r ∧
      Controls s t ∧ (∀ j, j.val < x ∨ G.limit ≤ j.val → t.mem j=s.mem j) ∧
      Current G u.state (u.p.editedPriority u.q.top es)
        (Plate.costAt u es false) (Plate.costAt u es true) f t x a (u.q.top+es.length) := by
  intro z G
  let pr := u.p.editedPriority u.q.top es
  let vs := Link.ordered pr G.labels
  have cnt : vs.length = 2*(u.q.labels.length+r) := Link.size _ _
  have base : x+8*(u.q.labels.length+r) < G.space.base := h.slots
  have fit := R.base.fit
  obtain ⟨v,k,run,bound,W,pv,mem,panels,first,second⟩ := both_sides R h P
  obtain ⟨t,tail,res,head⟩ := setup W.header (close_ok q)
  have U := W.keep h head (Changes.same (side:=false) res.mem)
  have arm := close_ready h head res
  have deck := deck_ready h first second panels U.base.align.normal arm res.mem
  refine ⟨_,_,.seq run tail,Nat.add_le_add_right bound _,
    fun j hj => (res.stable.controls j hj).trans (pv j hj),
    fun j hj => (congrFun res.mem j).trans (mem j hj),?_⟩
  change Keys G u.state _ _ t x a _ vs _ ∧ RankRoom G t vs.length
  have lay : x+4*vs.length ≤ G.space.base := by omega
  refine ⟨⟨⟨arm.header,deck,h.board.2,U.header.args .coord,?_,lay,U.slots,
    Link.all pr u.q.hl⟩,U.header.high,U.header.args .key,.inr ⟨by omega,?_⟩,
    by omega,by rw [List.length_map],U.base.after⟩,arm.last,?_,?_⟩
  · rw [cnt];exact arm.size
  · exact lay.trans_lt h.base_lt
  · have cap : G.limit+10*(u.q.labels.length+r)+2 < 2^b := h.room
    omega
  · rw [cnt];exact digits

end WMI.GX.Net.Physical.Book.Link.Build.Form
