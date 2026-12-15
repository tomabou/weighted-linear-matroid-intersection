import WMI.GXSelectorABI

/-!
# A selector visit is local to the addressed bank

Segment-local selection preserves the other banks (both open bits and
already emitted streams), the broadcast threshold, all distances and
the remaining selector header.
-/
namespace WMI.GX.Net.Physical.Book.Select
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Packed.Rows WMI.Search.Lanes Lane Lane.Stream

variable {E K : Type} {r b : ℕ} {g : Book E K r b} {s t z : State b} {a c : Bank}

def Same (g : Book E K r b) (a : Bank) (s t : State b) :=
  ∀ x, g.memory a x → t.mem x = s.mem x

def Keeps (g : Book E K r b) (a : Bank) (s t : State b) :=
  Same g a s t ∧ t.reg (endReg a) = s.reg (endReg a)

theorem remote (ne : a ≠ c) (fr : ∀ x, ¬g.memory a x → t.mem x = s.mem x) :
    Same g c s t := by
  intro x hx
  apply fr
  have := g.apart ne
  unfold memory at *
  omega

theorem Same.live {closed : Finset (V E r)} (same : Same g a s t) (hf : g.Fit)
    (h : g.Live a s closed) : g.Live a t closed := by
  intro j hj i
  have sp := g.work_fit a hf
  have hg := g.ends a
  unfold output at hg
  rw [same _ (by unfold memory;rw [word_exact (by omega)];omega)]
  exact h j hj i

theorem write_kept {p : ℕ} {js : List ℕ} (w : Written s p js) (sp : p+js.length < 2^b)
    (fr : ∀ x : Word b, p ≤ x.val → x.val < p+js.length → t.mem x = s.mem x) :
    Written t p js := by
  induction js generalizing p with
  | nil => trivial
  | cons j js ih =>
    rw [List.length_cons] at sp fr
    rw [Written] at w ⊢
    rw [fr _ (by rw [word_exact (by omega)]) (by rw [word_exact (by omega)];omega)]
    exact ⟨w.1,ih w.2 (by omega) (fun x hl hh => fr _ (by omega) (by omega))⟩

theorem Stable.trans (h : Stable s t) (h' : Stable t z) : Stable s z :=
  ⟨h'.1.trans h.1,fun _ hj hr => (h'.2 _ hj hr).trans (h.2 _ hj hr)⟩

theorem Keeps.trans (h : Keeps g a s t) (h' : Keeps g a t z) : Keeps g a s z :=
  ⟨fun x hx => (h'.1 x hx).trans (h.1 x hx),h'.2.trans h.2⟩

theorem early {d : ℕ} (clock : g.Broadcast s d)
    (fr : ∀ x : Word b, x.val < g.time+planes r → t.mem x = s.mem x)
    (fit : g.Fit) : g.Broadcast t d := by
  intro i
  have hc := clock i
  unfold Fit limit at fit
  refine ⟨hc.1,?_⟩
  intro j hj
  rw [fr _ (by rw [word_exact (by omega)];omega)]
  exact hc.2 j hj

variable [DecidableEq E] {m : Wave.Mark (V E r)}

def Issued (g : Book E K r b) (a : Bank) (t : State b) (m : Wave.Mark (V E r)) :=
  g.Posts a t m ∧ (t.reg (endReg a)).val = g.output a+(g.listed a m).length

theorem Issued.keep (h : Issued g a s m) (hf : g.Fit) (keep : Keeps g a s t) :
    Issued g a t m := by
  have sp := g.work_fit a hf
  have hg := g.ends a
  have yl : (Front.Emit.keys (g.group a) m).length ≤ (g.group a).length := by
    rw [Front.Emit.length_keys]
    exact List.length_filter_le _ _
  refine ⟨⟨keep.1.live hf h.1.1,write_kept h.1.2 (by omega) ?_⟩,by rw [keep.2,h.2]⟩
  intro x hx ht
  have lo : g.work a ≤ g.output a := by unfold output;omega
  exact keep.1 _ ⟨by omega,by omega⟩

structure Core (g : Book E K r b) (s : State b) (m : Wave.Mark (V E r)) : Prop where
  fits : g.Fit
  header : Header g s
  dist : Mate.Image g.directory s m.label
  clock : g.Broadcast s m.time

theorem invoke (h : Core g s m) (live : g.Live a s m.closed) :
    ∃ t, Exec (visit a) s (g.cost a m+12) t ∧ Core g t m ∧ Stable s t ∧ Issued g a t m ∧
      (t.reg 138 ≠ word b 0 ↔ s.reg 138 ≠ word b 0 ∨ g.listed a m ≠ []) ∧
      (∀ c, a ≠ c → Keeps g c s t) ∧
      ∀ x, ¬g.memory a x → t.mem x = s.mem x := by
  let u := execute (prepare a) s
  have same : u.mem = s.mem := rfl
  have img : Mate.Image g.directory u m.label := by
    intro v
    unfold Bits.Lane;rw [same];exact h.dist v
  have hc : g.Broadcast u m.time := by
    intro i
    unfold Bits.Lane;rw [same];exact h.clock i
  have hv : g.Live a u m.closed := by unfold Live;rw [same];exact live
  obtain ⟨v,e,post,flag,cursor,regs,mem⟩ := selected h.fits a img hc hv (h.header.startCall a h.fits)
  let endState := execute (finish a) v
  have run : Exec (visit a) s (g.cost a m+12) endState := by
    rw [show g.cost a m+12 = (prepare a).length+(g.cost a m+(finish a).length) by
      change g.cost a m+12 = 10+(g.cost a m+2);omega]
    exact .seq (block_exec _ _) (.seq e (block_exec _ _))
  have fr (x) (hx : ¬g.memory a x) : endState.mem x = s.mem x := mem _ hx
  have below (x : Word b) (hx : x.val < g.time+planes r) : endState.mem x = s.mem x :=
    fr _ (by have := g.work_lower a;unfold memory;omega)
  have save (j : Reg) (hj : 17 < j.val) (hr : j.val < 100 ∨ 121 < j.val)
      (ne : j ≠ endReg a) (n : j ≠ 138) : endState.reg j = s.reg j := by
    have last : saves j (block (finish a)) = true := by simp [saves,silent,block,finish,ne,n]
    rw [show endState = execute (finish a) v from rfl,saved (block_exec _ _) _ last,regs j hj hr]
    exact prep_save a j hj hr
  have stable : Stable s endState := by
    constructor
    · exact saved run 1 (by rcases a with ⟨i,j⟩;cases i <;> cases j <;> decide)
    · intro j hj hr
      apply save _ hj (by omega)
      · intro he;subst j;have := end_bounds a;omega
      · intro he;subst j
        change 138 < 95 ∨ 138 = 99 ∨ 121 < 138 ∧ (138:ℕ) ≠ 138 at hr
        omega
  refine ⟨endState,run,⟨h.fits,stable.header h.header,
    distance_frame h.dist (fun x hx => below x (by omega)),early h.clock below h.fits⟩,
    stable,⟨?_,(congrArg Fin.val (Select.post a v).1).trans cursor⟩,?_,?_,fr⟩
  · exact ⟨post.1,write_kept post.2 (by
      rw [Front.Emit.length_keys]
      change g.output a+(g.listed a m).length < _
      rw [←cursor]
      exact (v.reg 2).isLt) (fun _ _ _ => rfl)⟩
  · rw [show endState.reg 138 = _ from (Select.post a v).2,bor,flag,
      regs 138 (by decide) (by decide),show u = execute (prepare a) s from rfl,
      prep_save a _ (by decide) (by decide)]
  · intro c ne
    have hh := end_bounds c
    exact ⟨remote ne fr,save _ (by omega) (by omega) (end_ne (Ne.symm ne))
      (by intro he;rw [he] at hh;revert hh;decide)⟩

end WMI.GX.Net.Physical.Book.Select
