import WMI.PivotPlaneFlush

/-!
# Fixed Word-RAM loop for packed flush panels

Each visit selects min(remaining,width) using one runtime branch, invokes
the actual panel subprogram, advances both counters, and repeats. The loop
and the final history reset are charged, including control tests and jumps.
The loop skeleton is generic in one fixed subprogram, not in a supplied
list of panel lengths or code images.
-/
namespace WMI.PivotCache.PanelWalk
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneFlush

variable {b done rem width : ℕ} {s t : State b}

def probe : Op := .alu .lt 210 206 207
def choose : Cmd := .seq (.op probe)
  (.branch 210 (.op (.mov 208 206)) (block [.mov 208 207,.mov 208 208]))
def move : List Op := [.alu .add 205 205 208,.alu .sub 206 206 208]
def body (panel : Cmd) := Cmd.seq choose (.seq panel (block move))
def loop (panel : Cmd) := Cmd.loop 206 (body panel)
def init : List Op := [.lit 205 0,.lit 209 1]
def runPanels (panel : Cmd) := Cmd.seq (block init) (loop panel)
def flush (panel : Cmd) := Cmd.seq (runPanels panel) reset

structure Cursor (s : State b) (done rem width : ℕ) : Prop where
  pos : s.reg 205 = word b done
  remCount : s.reg 206 = word b rem
  span : s.reg 207 = word b width
  one : s.reg 209 = word b 1

structure Picked (s : State b) (done rem width : ℕ) : Prop where
  cur : Cursor s done rem width
  selected : s.reg 208 = word b (min rem width)

def Frame (panel : Cmd) : Prop :=
  Rows.saves 205 panel = true ∧ Rows.saves 206 panel = true ∧
  Rows.saves 207 panel = true ∧ Rows.saves 208 panel = true ∧ Rows.saves 209 panel = true

def Free (z : Reg) : Prop := z≠205 ∧ z≠206 ∧ z≠208 ∧ z≠209 ∧ z≠210

def Stable (P : ℕ → State b → Prop) : Prop :=
  ∀ k s t, s.mem = t.mem → (∀ z : Reg, Free z → s.reg z = t.reg z) → P k s → P k t

theorem Picked.frame {c : Cmd} {ticks : ℕ} (h : Picked s done rem width)
    (e : Exec c s ticks t) (p : Frame c) : Picked t done rem width :=
  ⟨⟨(Rows.saved e 205 p.1).trans h.cur.pos,(Rows.saved e 206 p.2.1).trans h.cur.remCount,
    (Rows.saved e 207 p.2.2.1).trans h.cur.span,(Rows.saved e 209 p.2.2.2.2).trans h.cur.one⟩,
    (Rows.saved e 208 p.2.2.2.1).trans h.selected⟩

private theorem choose_exec (h : Cursor s done rem width)
    (hr : rem < 2^b) (hw : width < 2^b) (hp : 1 < 2^b) :
    ∃ t, Exec choose s 4 t ∧ Picked t done rem width ∧ t.mem = s.mem ∧
      (∀ z : Reg, Free z → t.reg z = s.reg z) := by
  let v := probe.exec s
  have hq : v.reg 210 = word b (if rem < width then 1 else 0) := by
    change Bin.eval .lt (s.reg 206) (s.reg 207) = _
    rw [h.remCount,h.span,Bin.eval,word_exact hr,word_exact hw]
  by_cases hc : rem < width
  · rw [ite_eq_left hc] at hq
    let t := (Op.mov 208 206).exec v
    refine ⟨t,.seq .op (.yes (hq ▸ wNonzero hp (by decide)) .op),⟨⟨h.pos,h.remCount,h.span,h.one⟩,?_⟩,rfl,?_⟩
    · rw [Nat.min_eq_left hc.le]
      exact h.remCount
    · intro z hz
      exact (State.put_ne _ _ hz.2.2.1).trans (State.put_ne _ _ hz.2.2.2.2)
  · rw [ite_eq_right hc] at hq
    let t := execute [.mov 208 207,.mov 208 208] v
    refine ⟨t,.seq .op (.no hq (block_exec _ _)),⟨⟨h.pos,h.remCount,h.span,h.one⟩,?_⟩,rfl,?_⟩
    · rw [Nat.min_eq_right (by omega)]
      exact h.span
    · intro z hz
      exact (State.put_ne _ _ hz.2.2.1).trans
        ((State.put_ne _ _ hz.2.2.1).trans (State.put_ne _ _ hz.2.2.2.2))

private theorem loop_exec (panel : Cmd) (cost total : ℕ) (save : Frame panel)
    (P : ℕ → State b → Prop) (stable : Stable P)
    (step : ∀ done rem (v : State b), done+rem=total → 0 < rem → Picked v done rem width → P done v →
      ∃ w k, Exec panel v k w ∧ k ≤ cost ∧ P (done+min rem width) w)
    (hTotal : done+rem=total) (h : Cursor s done rem width) (hP : P done s)
    (hFit : total < 2^b) (hWidth : width < 2^b) (hpos : 0 < width) :
    ∃ t k, Exec (loop panel) s k t ∧ k ≤ 1+(8+cost)*Rows.parts rem width ∧
      Cursor t total 0 width ∧ P total t := by
  induction rem using Nat.strong_induction_on generalizing done s with
  | h rem ih =>
    by_cases he : rem=0
    · subst rem
      simp only [Nat.add_zero] at hTotal
      subst done
      exact ⟨s,1,.stop h.remCount,by simp [Rows.parts_zero hpos],h,hP⟩
    obtain ⟨v,hev,hv,hm,hvReg⟩ := choose_exec h (by omega) hWidth (by omega)
    obtain ⟨w,k,hew,hkc,hpw⟩ := step done rem v hTotal (Nat.pos_of_ne_zero he) hv
      (stable done s v hm.symm (fun z hz => (hvReg z hz).symm) hP)
    have hs := hv.frame hew save
    let u := execute move w
    have hu : Cursor u (done+min rem width) (rem-min rem width) width := ⟨by
      change Bin.eval .add (w.reg 205) (w.reg 208) = _
      rw [hs.cur.pos,hs.selected,wAdd],by
      change Bin.eval .sub (w.reg 206) (w.reg 208) = _
      rw [hs.cur.remCount,hs.selected,wSub (by omega) (by omega)],hs.cur.span,hs.cur.one⟩
    have hpU : P (done+min rem width) u := stable _ w u rfl
      (fun z hz => ((State.put_ne _ _ hz.2.1).trans (State.put_ne _ _ hz.1)).symm) hpw
    have hrem : rem-min rem width < rem := by omega
    obtain ⟨t,j,et,hjc,ht,hT⟩ := ih _ hrem (by omega) hu hpU
    have ex : Exec (loop panel) s (1+(4+(k+move.length))+1+j) t :=
      .more (h.remCount ▸ wNonzero (by omega) (by omega)) (.seq hev (.seq hew (block_exec _ _))) et
    have hb : 1+(4+(k+move.length))+1+j ≤ 1+(8+cost)*Rows.parts rem width := by
      rw [Rows.parts_step (Nat.pos_of_ne_zero he) hpos,Nat.mul_add,Nat.mul_one]
      simp only [move,List.length_cons,List.length_nil]
      omega
    exact ⟨t,_,ex,hb,ht,hT⟩

theorem run_exec (panel : Cmd) (cost total width : ℕ) (save : Frame panel)
    (P : ℕ → State b → Prop) (stable : Stable P)
    (step : ∀ done rem (v : State b), done+rem=total → 0 < rem → Picked v done rem width → P done v →
      ∃ w k, Exec panel v k w ∧ k ≤ cost ∧ P (done+min rem width) w)
    (hTotal : s.reg 206 = word b total) (hWidth' : s.reg 207 = word b width) (hP : P 0 s)
    (hFit : total < 2^b) (hWidth : width < 2^b) (hpos : 0 < width) :
    ∃ t k, Exec (runPanels panel) s k t ∧ k ≤ 3+(8+cost)*Rows.parts total width ∧
      Cursor t total 0 width ∧ P total t := by
  let v := execute init s
  have H : Cursor v 0 total width := ⟨rfl,hTotal,hWidth',rfl⟩
  have h' : P 0 v := stable _ s v rfl
    (fun z hz => ((State.put_ne _ _ hz.2.2.2.1).trans (State.put_ne _ _ hz.1)).symm) hP
  obtain ⟨t,k,he,ht,hh,htP⟩ := loop_exec panel cost total save P stable step (by omega) H h' hFit hWidth hpos
  exact ⟨t,2+k,.seq (block_exec _ _) he,by omega,hh,htP⟩

variable {F : Type} [Field F] {q r n addr ds L : ℕ} (enc : F ≃ Fin q) (C : Cache F r n)

theorem flush_exec (panel : Cmd) (cost total width : ℕ) (save : Frame panel)
    (hL : 0 < L) (hb : L ≤ b) (hpack : ∀ j : Fin n, j.val/L<total)
    (step : ∀ done rem (v : State b), done+rem=total → 0 < rem → Picked v done rem width →
      StateOf enc C v hL hb addr ds done →
      ∃ w k, Exec panel v k w ∧ k ≤ cost ∧ StateOf enc C w hL hb addr ds (done+min rem width))
    (hTotal : s.reg 206 = word b total) (hWidth' : s.reg 207 = word b width)
    (hP : StateOf enc C s hL hb addr ds 0)
    (hFit : total < 2^b) (hWidth : width < 2^b) (hpos : 0 < width) :
    ∃ t k, Exec (flush panel) s k t ∧ k ≤ 4+(8+cost)*Rows.parts total width ∧
      t.reg 85 = word b 0 ∧ StateOf enc C.flush t hL hb addr ds 0 := by
  let P (d : ℕ) (s : State b) := StateOf enc C s hL hb addr ds d
  have stable : Stable P := by
    intro d s t hm _ hh a j x
    change (t.mem _).val.testBit _ = true ↔ _
    rw [← hm]
    exact hh a j x
  obtain ⟨t,k,he,hcost,_,hout⟩ := run_exec panel cost total width save P stable step hTotal hWidth' hP hFit hWidth hpos
  obtain ⟨u,hu,h0,_,himg⟩ := commit enc C hpack hout
  exact ⟨u,k+1,.seq he hu,by omega,h0,himg⟩

/-- Canonical number of packets covers every live scalar column. -/
theorem covers (hL : 0 < L) (j : Fin n) : j.val/L < Rows.parts n L := by
  have h := Nat.div_add_mod (n+L-1) L
  have h' := Nat.mod_lt (n+L-1) hL
  have hn := j.isLt
  apply (Nat.div_lt_iff_lt_mul hL).2
  unfold Rows.parts
  rw [Nat.mul_comm]
  omega

/-- Canonical-stride adapter for the output of PlaneBaseline. -/
theorem flush_canonical (panel : Cmd) (cost width : ℕ) (save : Frame panel)
    (hL : 0 < L) (hb : L ≤ b)
    (step : ∀ done rem (v : State b), done+rem=Rows.parts n L → 0 < rem →
      Picked v done rem width → StateOf enc C v hL hb addr (Rows.stride n q L) done →
      ∃ w k, Exec panel v k w ∧ k ≤ cost ∧ StateOf enc C w hL hb addr (Rows.stride n q L) (done+min rem width))
    (hTotal : s.reg 206 = word b (Rows.parts n L)) (hWidth' : s.reg 207 = word b width)
    (hP : StateOf enc C s hL hb addr (Rows.stride n q L) 0)
    (hFit : Rows.parts n L < 2^b) (hWidth : width < 2^b) (hpos : 0 < width) :
    ∃ t k, Exec (flush panel) s k t ∧ k ≤ 4+(8+cost)*Rows.parts (Rows.parts n L) width ∧
      t.reg 85 = word b 0 ∧ StateOf enc C.flush t hL hb addr (Rows.stride n q L) 0 :=
  flush_exec enc C panel cost _ width save hL hb (covers hL) step hTotal hWidth' hP hFit hWidth hpos

end WMI.PivotCache.PanelWalk

