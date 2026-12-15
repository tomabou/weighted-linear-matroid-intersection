import WMI.GXEmit

/-!
# One physical program: initialize, search, extract and lift

No trace, distances, threshold, fuel or minimum are encoded in the
input. The logical key tape can be in any complete endpoint order;
the static coordinate index is in that same order.  The returned
priorities are the lifted keys before order compression.
-/
namespace WMI.GX.Net.Physical.Book.Link
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p a n D top Δ : ℕ} {g : Book E K r b} {s t z : State b}
variable {vs : List (V E r)} {es : List Adjust.Entry}

def start := Cmd.seq code (.op (.mov 225 135))
def search := Cmd.seq start Dispatch.packed
def program := Cmd.seq search Emit.applyCode

def overhead (n r b k : ℕ) := ticks n r b k + 1 + Emit.cost k r

def Unchanged (g : Book E K r b) (s t : State b) (a n : ℕ) :=
  ∀ x : Word b, (x.val < g.space.base ∨ g.limit ≤ x.val) →
    (x.val < a ∨ a+4*n ≤ x.val) → t.mem x = s.mem x

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r}

structure Keys (g : Book E K r b) (q : c.At) (X Y : Labels E r) (s : State b)
    (p a top : ℕ) (vs : List (V E r)) (es : List Adjust.Entry) : Prop extends
    Start g q X Y s p vs where
  high : s.reg 226 = word b top
  keys : s.reg 230 = word b a
  gap : p+4*vs.length ≤ a ∨ (a+4*vs.length ≤ p ∧ p+4*vs.length < 2^b)
  space : a+4*vs.length ≤ g.space.base
  len : vs.length = es.length
  old : Emit.Old s a es

theorem launch (h : Start g q X Y s p vs) :
    ∃ t, Exec start s (ticks g.labels.length r b vs.length + 1) t ∧
      Dispatch.Prepared g q X Y t ∧ Dispatch.Outer g s t ∧ WMI.PivotCache.Bank.Controls s t ∧
      (t.reg 225).val = planes r ∧ ∀ j : Reg, 225 < j.val → t.reg j = s.reg j := by
  obtain ⟨u,e,reg,fr,hw⟩ := setup h
  let t := (Op.mov 225 135).exec u
  have keep (j : Reg) (hj : j ≠ 225) : t.reg j = u.reg j := State.put_ne _ _ hj
  have he (a : Bank) (j : ℕ) : Dispatch.addr t a j = Dispatch.addr u a j := by
    rw [Dispatch.addr,Dispatch.addr,keep _ (by
      have := Dispatch.table_bnd a
      intro eq;rw [eq] at this;revert this;decide)]
  have deck : Dispatch.Deck g q X Y t := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨i,j⟩;cases i <;> cases j <;> exact hw.deck.output _
    · intro a j hj
      rw [he]; exact hw.deck.low _ _ hj
    · intro a j v hv
      have hj : j < (g.group a).length := by
        by_contra! hn;rw [List.getElem?_eq_none hn] at hv;contradiction
      rw [he]
      exact (hw.deck.cards _ _ _ hv).keep (Still.of_mem rfl) (hw.deck.low _ _ hj)
  have hd : Select.Header g t := by
    refine ⟨hw.header.big,hw.header.stride,?_,?_,?_,hw.header.width,hw.header.bits,hw.header.time⟩
    · rintro ⟨i,j⟩;cases i <;> cases j <;> exact hw.header.data _
    · rintro ⟨i,j⟩;cases i <;> cases j <;> exact hw.header.start _
    · rintro ⟨i,j⟩;cases i <;> cases j <;> exact hw.header.count _
  refine ⟨t,.seq e .op,⟨hw.fits,hd,deck,hw.rank,hw.bound,hw.dist,hw.pending⟩,fr,?_,
    hw.header.width,?_⟩
  · intro j hj
    have ne : j ≠ 225 := by rintro rfl;revert hj;decide
    exact (keep _ ne).trans (reg.controls _ hj)
  · intro j hj
    exact (keep _ (by rintro rfl;omega)).trans (reg j (by omega))

variable [DecidableEq K] [Fintype E]

def distances (g : Book E K r b) (q : c.At) (X Y : Labels E r) :=
  Dist.run (edges q X Y g.labels) (Net.initial q) (Fintype.card (V E r))

theorem capped (g : Book E K r b) (q : c.At) (X Y : Labels E r) (v : V E r) :
    distances g q X Y v ≤ 5*r+1 := by
  apply (Dist.run_le _ _ _ _).trans
  rcases initial_cases q v with hh|hh <;> omega

theorem through (net : Desc.Network g q X Y Δ) (h : Keys g q X Y s p a top vs es) :
    ∃ k t, Exec search s k t ∧
      k ≤ ticks g.labels.length r b vs.length + 1 + 40*Dispatch.reservation g q X Y ∧
      WMI.PivotCache.Bank.Controls s t ∧ Dispatch.Outer g s t ∧
      Emit.Args g q t p a top vs es ∧ Mate.Image g.directory t (distances g q X Y) := by
  obtain ⟨u,eu,prep,fr,ctrl,width,rk⟩ := launch h.toStart
  obtain ⟨k,t,e,hk,ctr',fr',reg,img⟩ := Dispatch.clocked net prep
  have controls : WMI.PivotCache.Bank.Controls s t :=
    fun j hj => (ctr' j hj).trans (ctrl j hj)
  have kept (j : Reg) (hj : 225 < j.val) : t.reg j = s.reg j :=
    (reg _ (by omega)).trans (rk _ hj)
  have low := fr.trans fr'
  have hs : g.space.base < 2^b := (Nat.le_add_right _ _).trans_lt g.space.capacity
  refine ⟨_,t,.seq eu e,Nat.add_le_add_left hk _,controls,low,?_,img⟩
  refine ⟨(controls 102 (by decide)).trans h.header.rank,?_,
    (kept 226 (by decide)).trans h.high,(kept 227 (by decide)).trans h.coords,
    (kept 230 (by decide)).trans h.keys,(kept 231 (by decide)).trans h.size,
    h.header.ports.big,h.bound,?_,h.cover,?_,h.gap,h.space⟩
  · rw [reg 225 (by decide),width]
  · exact h.slots.keep (h.layout.trans_lt hs) (fun x _ hx => low _ (.inl (hx.trans_le h.layout)))
  · have space : a+4*es.length ≤ g.space.base := by rw [←h.len];exact h.space
    exact h.old.keep (space.trans_lt hs) (fun x _ hx => low _ (.inl (hx.trans_le space)))

theorem run (net : Desc.Network g q X Y Δ) (h : Keys g q X Y s p a top vs es)
    (cut : Emit.Cut q (distances g q X Y) D)
    (agree : vs.map (distances g q X Y) = es.map Adjust.Entry.dist)
    (legal : ∀ e ∈ es, Adjust.Legal b top D e)
    (prio : (D+1)*(top+1) ≤ 2^b) :
    ∃ k t, Exec program s k t ∧
      k ≤ overhead g.labels.length r b vs.length + 40*Dispatch.reservation g q X Y ∧
      WMI.PivotCache.Bank.Controls s t ∧ Unchanged g s t a vs.length ∧
      Adjust.Tape t a (es.map (Adjust.update top D)) ∧
      Mate.Image g.directory t (distances g q X Y) := by
  obtain ⟨k,u,eu,hk,ctrl,fr,args,img⟩ := through net h
  obtain ⟨t,e,tape,out,fin⟩ := Emit.execute_apply args img cut (capped g q X Y) agree legal prio
  refine ⟨_,t,.seq eu e,?_,fun j hj => (Emit.controls e j hj).trans (ctrl j hj),
    fun x hx hy => (out x hy).trans (fr x hx),tape,fin⟩
  unfold overhead
  omega

end WMI.GX.Net.Physical.Book.Link
