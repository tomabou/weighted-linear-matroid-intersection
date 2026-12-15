import WMI.PivotMirrorFrame
import WMI.PackedLocate
import WMI.PivotMove

/-! # Physical label exchange and preparation of a packed append
There is no separate permanent-label input: the code reads the old
forward map, then swaps both dictionaries before numerical appends.
Only the inactive V row is written; the active count is unchanged.
-/
namespace WMI.PivotCache.PackedPrep
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n L raw fwd inv : ℕ}
  {s t : State b} {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b}
  {C : Cache F r (r+n)} {i : Fin r} {j : Fin n}
  {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r}

def code (e : F ≃ Fin q) : Cmd :=
  .seq (block Move.select) (.seq (block Labels.exchange)
    (.seq (PlaneVAppend.code e) Locate.code))

def ticks (q k n L enter : ℕ) :=
  4+(11+(PlaneVAppend.cost q k (Rows.parts n L)+(6+5*(enter/L))))

def geomReg (z : Reg) : Prop := (212≤z.val ∧ z.val≤219) ∨ z.val=222 ∨ z.val=255

theorem anchor_eq {G : Geometry b} {p : ℕ} (h : Anchors s G r p)
    (keep : ∀ z, geomReg z → t.reg z=s.reg z) : Anchors t G r p := by
  constructor
  all_goals
    rw [keep _ (by unfold geomReg; decide)]
    first | exact h.offset | exact h.left | exact h.left_stride | exact h.right |
      exact h.right_stride | exact h.dest | exact h.rows | exact h.scratch |
      exact h.dst_stride | exact h.count

/-- Search-queue pointers and the persistent geometry are not overwritten. -/
def Keep (z : Reg) : Prop :=
  geomReg z ∨ z.val=85 ∨ (100≤z.val ∧ z.val≤104) ∨ z.val=141 ∨
  z.val=163 ∨ z.val=165 ∨ z.val=170 ∨ z.val=178 ∨ z.val=179 ∨
  z.val=251 ∨ z.val=252

theorem select_saved (z : Reg) (h : Keep z) :
    Rows.saves z (block Move.select) = true := by
  unfold Keep geomReg at h
  have ne (c : Reg) (hc : c.val = 78 ∨ c.val=93 ∨ c.val=96) : z ≠ c := by
    intro eq; subst c; omega
  simp [Move.select,block,Rows.saves,Rows.silent,ne 78 (by decide),ne 93 (by decide),ne 96 (by decide)]

theorem exchange_saved (z : Reg) (h : Keep z ∨ z.val=93) :
    Rows.saves z (block Labels.exchange) = true := by
  simp only [Keep,geomReg] at h
  have ne (c : Reg) (hc : 105≤c.val ∧ c.val≤110) : z ≠ c := by
    intro eq; subst c; omega
  simp [Labels.exchange,block,Rows.saves,Rows.silent,
    ne 105 (by decide),ne 106 (by decide),ne 107 (by decide),
    ne 108 (by decide),ne 109 (by decide),ne 110 (by decide)]

theorem v_saved (z : Reg) (h : Keep z ∨ z.val=93) :
    Rows.saves z (PlaneVAppend.code e) = true := by
  apply PlaneVRefine.saves
  unfold PlaneVRefine.Preserved
  simp only [Keep,geomReg] at h
  omega

theorem located_saved (z : Reg) (h : Keep z) : Rows.saves z Locate.code = true := by
  apply Locate.saves
  unfold Keep geomReg at h
  omega

theorem saves (z : Reg) (h : Keep z) : Rows.saves z (code e) = true := by
  simp [code,Rows.saves,select_saved z h,exchange_saved z (Or.inl h),
    v_saved z (Or.inl h),located_saved z h]

omit [Field F] in
theorem labels_keep {p : Fin r ⊕ Fin n ≃ Fin (r+n)}
    (h : Labels.Image s fwd inv p) (hsep : inv+(r+n)≤raw)
    (fr : ∀ a : Word b, a.val<raw → t.mem a=s.mem a) : Labels.Image t fwd inv p := by
  have hlo := h.bound.lo
  have hhi := h.bound.hi
  refine ⟨h.bound,fun x => ?_,fun x => ?_⟩
  · have hx := Labels.slot_lt x
    rw [fr _ (by rw [word_exact (by omega)]; omega)]
    exact h.fwd x
  · have hx := (p x).isLt
    rw [fr _ (by rw [word_exact (by omega)]; omega)]
    exact h.inv x

omit [Field F] in
theorem select_column (H : Labels.Args s fwd inv i j) (h : Labels.Image s fwd inv z.labels) :
    (execute Move.select s).reg 93 = word b (z.free j).val := by
  change s.mem (Bin.eval .add (s.reg 100) (Bin.eval .add (s.reg 102) (s.reg 104))) = _
  rw [H.labels,H.rows,H.entering,wAdd,wAdd]
  exact h.fwd (.inr j)

abbrev g (b raw q r n L : ℕ) := Mirror.layout b raw q r (r+n) L

/-- The union of the two slot maps and this cache's local arena contains
all writes. In particular, another resident cache can frame the call. -/
def External (s t : State b) (fwd inv raw stop r n : ℕ) : Prop :=
  ∀ a : Word b, (a.val<fwd ∨ inv+(r+n)≤a.val) →
    (a.val<raw ∨ stop≤a.val) → t.mem a=s.mem a

theorem exec (H : Mirror.Ready e C s hL hb raw) (hk : C.history.length≤r)
    (A : Labels.Args s fwd inv i j) (P : Labels.Image s fwd inv z.labels)
    (hsep : inv+(r+n)≤raw) (cols : s.reg 251=word b (r+n))
    (lanes : s.reg 252=word b L) :
    ∃ t, Exec (code e) s (ticks q C.history.length (r+n) L (z.free j).val) t ∧
      Mirror.Ready e C t hL hb raw ∧ Labels.Image t fwd inv (z.swap i j).labels ∧
      t.reg 239 = word b ((z.free j).val/L) ∧ t.reg 240 = word b ((z.free j).val%L) ∧
      (∀ (k : Fin (C.push (C.prepare i (z.free j))).history.length) (p : Fin (Rows.parts (r+n) L))
        (lane : Fin b), lane.val<L →
        Enc (Image.codec e) t (word b ((g b raw q r n L).pR+k.val*(g b raw q r n L).sR+p.val*q)) lane
          (Gather.rightOperand (C.push (C.prepare i (z.free j))) 0 L (Rows.parts (r+n) L) lane k p)) ∧
      External s t fwd inv raw (Start.offset (Mirror.head raw r) q r (r+n) L) r n := by
  let s₀ := execute Move.select s
  have hs₀ : Exec (block Move.select) s 4 s₀ := block_exec _ _
  have hCol := select_column A P
  have hA₀ : Labels.Args s₀ fwd inv i j := by
    constructor
    all_goals
      rw [Rows.saved hs₀ _ (select_saved _ (by unfold Keep geomReg; decide))]
      first | exact A.labels | exact A.inverse | exact A.rows | exact A.leaving | exact A.entering
  have hP₀ : Labels.Image s₀ fwd inv z.labels := ⟨P.bound,P.fwd,P.inv⟩
  obtain ⟨s₁,hs₁,P₁,_,Fr₁⟩ := Labels.exchange_exec hA₀ hP₀
  have keep₁ : ∀ reg : Reg, Keep reg → s₁.reg reg=s.reg reg := fun w hw =>
    (Rows.saved hs₁ _ (exchange_saved _ (Or.inl hw))).trans (Rows.saved hs₀ _ (select_saved _ hw))
  have hInv := P.bound.hi
  have hFwd := P.bound.lo
  have protect₁ (a : Word b) (ha : a.val<fwd ∨ inv+(r+n)≤a.val) : s₁.mem a=s.mem a := by
    rw [Fr₁]
    · rfl
    · intro x eq
      have hx := Labels.slot_lt x
      rw [eq,word_exact (by omega)] at ha
      omega
    · intro x eq
      have hx := x.isLt
      rw [eq,word_exact (by omega)] at ha
      omega
  have H₁ := MirrorFrame.uniform H hk (fun a ha => protect₁ a (Or.inr (by omega)))
    (anchor_eq H.packed.anchors (fun w hw => keep₁ w (Or.inl hw)))
    ((keep₁ 85 (by unfold Keep geomReg; decide)).trans H.packed.active)
  let G := g b raw q r n L
  have M := PlaneVRefine.more_room e C H₁ hk
  have npos : 0<r+n := by have := i.isLt; omega
  obtain ⟨s₂,hs₂,Fr₂,V⟩ := PlaneVAppend.appendV_exec e C G hL hb H₁.packed M i npos
    ((keep₁ 103 (by unfold Keep geomReg; decide)).trans A.leaving)
    ((keep₁ 251 (by unfold Keep geomReg; decide)).trans cols)
    ((keep₁ 252 (by unfold Keep geomReg; decide)).trans lanes)
  have hLeft : raw≤G.pR := by
    change raw≤Start.right (Mirror.head raw r) q r
    unfold Start.right Mirror.head
    omega
  have hParts := H₁.packed.room.rightStride
  have hEnd := M.vBeforeBase
  have hScratch := H₁.packed.room.dstFit
  have hMore := M.extraScratch
  change G.addr+G.ds+r*G.ds≤G.scratch at hScratch
  change G.scratch+2*q≤G.offset.val at hMore
  have hOff : G.offset.val=Start.offset (Mirror.head raw r) q r (r+n) L := word_exact H.fit
  have hDst : PlaneVAppend.dst C G = G.pR+C.history.length*G.sR := rfl
  have hMul : (C.history.length+1)*G.sR=C.history.length*G.sR+G.sR := Nat.succ_mul _ _
  have hAll : PlaneVAppend.dst C G+Rows.parts (r+n) L*q≤G.addr := by
    change G.pR+(C.history.length+1)*G.sR≤G.addr at hEnd
    change Rows.parts (r+n) L*q≤G.sR at hParts
    omega
  let vb := MirrorFrame.low raw q r (r+n) L C.history.length
  let ab := Start.address (Mirror.head raw r) q r (r+n)
  let sb := Start.scratch (Mirror.head raw r) q r (r+n) L
  let tb := Mirror.table raw q r (r+n) L
  let ob := Start.offset (Mirror.head raw r) q r (r+n) L
  let span := Rows.parts (r+n) L*q
  have raw_v : raw≤vb := hLeft.trans (Nat.le_add_right _ _)
  have v_a : vb+span≤ab := hAll
  have a_s : ab≤sb := Nat.le_add_right _ _
  have s_t : sb+2*q≤tb := by
    change sb+2*q≤sb+2*q+(r+1)+(r+1)
    omega
  have s_o : sb+2*q≤ob := by
    change sb+2*q≤G.offset.val at hMore
    rw [hOff] at hMore
    exact hMore
  have hFrame (a : Word b) (hv : a.val<vb ∨ vb+span≤a.val)
      (hm : a.val<sb ∨ sb+q≤a.val) (ha : a.val<sb+q ∨ sb+2*q≤a.val) :
      s₂.mem a=s₁.mem a := by
    exact Fr₂ a hv hm (by change a.val<sb+q ∨ sb+q+q≤a.val; omega)
  have Frv : MirrorFrame.Saved s₁ s₂ raw q r (r+n) L C.history.length := by
    intro a ha
    change (_ ∧ a.val<vb) ∨ (ab≤a.val ∧ a.val<sb) ∨ (tb≤a.val ∧ _) at ha
    have vb_ab : vb≤ab := (Nat.le_add_right _ _).trans v_a
    rcases ha with h|h|h
    · exact hFrame a (Or.inl h.2) (Or.inl (h.2.trans_le (vb_ab.trans a_s)))
        (Or.inl (h.2.trans_le ((vb_ab.trans a_s).trans (Nat.le_add_right _ _))))
    · exact hFrame a (Or.inr (v_a.trans h.1)) (Or.inl h.2)
        (Or.inl (h.2.trans_le (Nat.le_add_right _ _)))
    · have ht : sb+2*q≤a.val := s_t.trans h.1
      have ha : ab≤a.val := a_s.trans ((Nat.le_add_right _ _).trans ht)
      have hq : sb+q≤a.val := by omega
      exact hFrame a (Or.inr (v_a.trans ha)) (Or.inr hq) (Or.inr ht)
  have keep₂ : ∀ w : Reg, Keep w → s₂.reg w=s₁.reg w :=
    fun w hw => Rows.saved hs₂ _ (v_saved _ (Or.inl hw))
  have H₂ := MirrorFrame.keep H₁ hk Frv (anchor_eq H₁.packed.anchors (fun w hw => keep₂ w (Or.inl hw)))
    ((keep₂ 85 (by unfold Keep geomReg; decide)).trans H₁.packed.active)
  have protect₂ (a : Word b) (ha : a.val<raw ∨ Start.offset (Mirror.head raw r) q r (r+n) L≤a.val) :
      s₂.mem a=s₁.mem a := by
    have vb_ab : vb≤ab := (Nat.le_add_right _ _).trans v_a
    rcases ha with h|h
    · have h' := h.trans_le (raw_v.trans (vb_ab.trans a_s))
      exact hFrame a (Or.inl (h.trans_le raw_v)) (Or.inl h')
        (Or.inl (h'.trans_le (Nat.le_add_right _ _)))
    · change ob≤a.val at h
      have h' := s_o.trans h
      have hq : sb+q≤a.val := by omega
      have ha : ab≤a.val := a_s.trans ((Nat.le_add_right _ _).trans h')
      exact hFrame a (Or.inr (v_a.trans ha)) (Or.inr hq) (Or.inr h')
  have hCol₂ : s₂.reg 93=word b (z.free j).val := by
    rw [Rows.saved hs₂ 93 (v_saved _ (Or.inr rfl)),Rows.saved hs₁ 93 (exchange_saved _ (Or.inr rfl))]
    exact hCol
  have hLane₂ := (keep₂ 252 (by unfold Keep geomReg; decide)).trans ((keep₁ 252 (by unfold Keep geomReg; decide)).trans lanes)
  obtain ⟨t,he,hq',hr',hm⟩ := Locate.locate_exec hCol₂ hLane₂ hL (hb.trans_lt Nat.lt_two_pow_self)
    ((z.free j).isLt.trans M.nFit)
  have H₃ := MirrorFrame.uniform H₂ hk (fun a _ => congrFun hm a)
    (anchor_eq H₂.packed.anchors (fun w hw => Rows.saved he _ (located_saved _ (Or.inl hw))))
    ((Rows.saved he 85 (located_saved _ (by unfold Keep geomReg; decide))).trans H₂.packed.active)
  have P₂ := labels_keep P₁ hsep (fun a ha => protect₂ a (Or.inl ha))
  have P₃ := labels_keep P₂ hsep (fun a _ => congrFun hm a)
  have hw := PlaneVRefine.right_after e C G H₁.packed i (z.free j) V Fr₂
  refine ⟨t,.seq hs₀ (.seq hs₁ (.seq hs₂ he)),H₃,P₃,hq',hr',fun k p lane hLane => ?_,
    fun a h₁ h₂ => (congrFun hm a).trans ((protect₂ a h₂).trans (protect₁ a h₁))⟩
  have hv := hw k p lane hLane
  intro x
  unfold hit
  rw [hm]
  exact hv x

end WMI.PivotCache.PackedPrep

