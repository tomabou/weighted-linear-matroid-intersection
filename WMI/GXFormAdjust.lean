import WMI.GXFormStage

/-! # One charged controller from live edited prices through the next normalized ranks -/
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

variable [DecidableEq K] [Fintype E] {M cap : ℕ} {next : Stage c E E}

def controller (q z : ℕ) := Cmd.seq (prepare q z) adjustRank
def debit (q z b : ℕ) (entry : Stage.Receipt c E E) :=
  prepareCost q z b entry.1.q.labels.length r + Stage.adjustedCost b entry

def unchanged (G : Book E K r b) (q x a : ℕ) (s t : State b) :=
  ∀ j, (j.val < x ∨ (rack G q x).stop ≤ j.val) →
    (j.val < a ∨ a+8*(G.labels.length+r) ≤ j.val) → t.mem j=s.mem j

theorem restart (miss : u.Restart next cap es) (R : Setup u es a x y f F s)
    (h : Fits (u.book nd S) q x (codec.index 0))
    (P : Panels (u.book nd S) q x codec s)
    (digits : Cost.Radix.baseBits (2*(u.q.labels.length+r))*8 ≤ b)
    (clock : u.ClockEnvelope u.q.labels.length)
    (small : u.Small M) (fit : 2*(M+1+5*r) < 2^b)
    (room : ∀ e m, 5*r+1+(Mate.distance c (Plate.costAt u es false)
      (Plate.costAt u es true) e m).toNat < 2^b) :
    let z := codec.index 0
    let G := u.book nd S
    let d := distances G u.state (Plate.costAt u es false) (Plate.costAt u es true)
    let n := 2*(u.q.labels.length+r)
    ∃ k t, Exec (controller q z) s k t ∧ k ≤ debit q z b (u,cap,es) ∧
      Controls s t ∧ unchanged G q x a s t ∧
      t.reg 230 = word b a ∧ t.reg 231 = word b n ∧ t.reg 242 = word b G.limit ∧
      Output next.p next.q.labels next.x next.y d t a ∧ Mate.Image G.directory t d ∧
      Sorted next.p next.q.labels next.x next.y d t G.limit := by
  intro z G d n
  obtain ⟨v,l,run,hl,hv,frame,input⟩ := issue R h P digits
  obtain ⟨k,t,done,hk,ht,mem,post⟩ :=
    miss.adjusted R.base.hr nd S v f clock small fit room input
  refine ⟨_,_,.seq run done,Nat.add_le_add hl hk,
    fun j hj => (ht j hj).trans (hv j hj),?_,post⟩
  intro j hj hd
  have top : (rack G q x).stop = G.limit+5*n+2 := by
    rw [h.limit]
    change (rack G q x).limit + 10*(u.q.labels.length+r)+2 =
      (rack G q x).limit+5*(2*(u.q.labels.length+r))+2
    omega
  have lo : x < G.space.base := lt_of_le_of_lt (Nat.le_add_right _ _) h.slots
  have a₁ : j.val < G.space.base ∨ G.limit+5*n+2 ≤ j.val :=
    hj.imp (·.trans lo) (fun h => top.ge.trans h)
  have a₂ : j.val < x ∨ G.limit ≤ j.val := hj.imp_right (fun h => by rw [top] at h;omega)
  have a₃ : j.val < a ∨ a+4*n ≤ j.val := by
    change _ ∨ a+8*(u.q.labels.length+r) ≤ _ at hd
    unfold n
    omega
  exact (mem j a₁ a₃).trans (frame j a₂)

end WMI.GX.Net.Physical.Book.Link.Build.Form
