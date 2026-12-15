import WMI.PivotMirror

/-!
# Cold packing with a scalar factor mirror and a single shared field table

Registers 11,12,13,15,17 initially carry the scalar source, start of the
arena, column count, row count and lane count. Only the encoded scalar
matrix is required in memory. All table cells are written by fixed code.
-/
namespace WMI.PivotCache.Mirror
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n u lanes src : ℕ}
  {s t : State b} {e : F ≃ Fin q} {C : Cache F r n}
  {hL : 0 < lanes} {hb : lanes ≤ b}

def reserve : List Op :=
  [.mov 251 13,.mov 252 17,.lit 94 1,.alu .add 94 15 94,.alu .mul 94 15 94,.alu .add 12 12 94]

def locate (q : ℕ) : List Op :=
  [.lit 95 (2*q),.alu .add 95 214 95,.lit 94 1,.alu .add 94 213 94,
   .alu .add 95 95 94,.alu .add 95 95 94]

def boot (e : F ≃ Fin q) := Cmd.seq (block reserve) (.seq (Start.code q)
  (.seq (block (locate q)) (FieldInit.code e)))

def ticks (q r n lanes : ℕ) := 6+(Start.ticks q r n lanes+(6+4*FieldInit.span q))

theorem reserve_args (H : Start.Args s src u r n lanes) :
    Start.Args (execute reserve s) src (head u r) r n lanes := by
  refine ⟨H.input,?_,H.cols,H.rows,H.lanes⟩
  change Bin.eval .add (s.reg 12) (Bin.eval .mul (s.reg 15)
    (Bin.eval .add (s.reg 15) (word b 1))) = _
  rw [H.first,H.rows,wAdd,wMul,wAdd]
  rfl

theorem locate_args (H : Anchors s (layout b u q r n lanes) r (Rows.parts n lanes)) :
    (execute (locate q) s).reg 95 = word b (table u q r n lanes) := by
  change Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 214) (word b (2*q)))
    (Bin.eval .add (s.reg 213) (word b 1))) (Bin.eval .add (s.reg 213) (word b 1)) = _
  rw [H.scratch,H.rows,wAdd,wAdd,wAdd,wAdd]
  rfl

theorem init_saves (e : F ≃ Fin q) (z : Reg) (hz : z.val ≤ 85 ∨ 97 < z.val) :
    Rows.saves z (.seq (block (locate q)) (FieldInit.code e)) = true := by
  have h94 : z ≠ 94 := by intro h; subst z; revert hz; decide
  have h95 : z ≠ 95 := by intro h; subst z; revert hz; decide
  have h96 : z ≠ 96 := by intro h; subst z; revert hz; decide
  have h97 : z ≠ 97 := by intro h; subst z; revert hz; decide
  have hs : ∀ xs, Rows.saves z (block (FieldInit.emit xs)) = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change Rows.saves z (block (FieldInit.cell x ++ FieldInit.emit xs)) = true
      simp [FieldInit.cell,block,Rows.saves,Rows.silent,ih,h96,h97]
  simp [locate,FieldInit.code,block,Rows.saves,Rows.silent,hs,h94,h95]

theorem state_frame {addr ds top : ℕ}
    (hd : Rows.parts n lanes * q ≤ ds)
    (hr : addr+r*ds ≤ top) (ht : top ≤ 2^b)
    (H : PlaneFlush.StateOf e C s hL hb addr ds 0)
    (fr : ∀ a : Word b, addr ≤ a.val → a.val < top → t.mem a = s.mem a) :
    PlaneFlush.StateOf e C t hL hb addr ds 0 := by
  intro i j x
  have hrow := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt i.isLt)
  have hcol := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (PanelWalk.covers hL j))
  rw [Nat.succ_mul] at hrow hcol
  have hx := (e x).isLt
  have h := H i j x
  unfold hit at h ⊢
  rw [show slot (Image.codec e) (word b (addr+i.val*ds+j.val/lanes*q)) x =
    word b (addr+i.val*ds+j.val/lanes*q+(e x).val) from wAdd _ _] at h ⊢
  have hv := word_exact (b:=b)
    (show addr+i.val*ds+j.val/lanes*q+(e x).val < 2^b by omega)
  rw [fr _ (by rw [hv]; omega) (by rw [hv]; omega)]
  exact h

theorem install (H : Resident e C s hL hb (layout b u q r n lanes))
    (fit : Start.offset (head u r) q r n lanes < 2^b) (hempty : C.history.length = 0) :
    ∃ t, Exec (.seq (block (locate q)) (FieldInit.code e)) s (6+4*FieldInit.span q) t ∧
      Load.Outside s t (table u q r n lanes) (FieldInit.span q) ∧ Ready e C t hL hb u := by
  have fit₀ := (table_end u q r n lanes).trans_lt fit
  obtain ⟨he,_,ha,hm,hs,hi,hf⟩ := FieldInit.install e (locate_args H.anchors) fit₀.le
  have h := Exec.seq (block_exec _ _) he
  refine ⟨_,h,hf,⟨⟨H.anchors.frame h ?_,?_,H.room,?_,?_⟩,fit,?_,hs,ha,hm,hi⟩⟩
  · intro z hz
    exact init_saves e z (Or.inr (lt_of_lt_of_le (by decide) hz.1))
  · rw [Rows.saved h 85 (init_saves e _ (by decide))]
    exact H.active
  · refine state_frame (top:=table u q r n lanes) le_rfl ?_ (by omega) H.base
      (fun a _ ha => hf a (Or.inl ha))
    simp only [layout,Start.geometry,table,Start.scratch]
    rw [Nat.succ_mul]
    omega
  · constructor
    · intro _ j; exact Fin.elim0 (Fin.cast hempty j)
    · intro i; exact Fin.elim0 (Fin.cast hempty i)
  · intro i
    rw [List.length_eq_zero_iff.mp hempty]
    trivial

def degree (q g : ℕ) := Start.degree q (2*g+2)

theorem extent {N g : ℕ} (hrn : r ≤ n) (hn : n ≤ (N+2)^g)
    (hu : u ≤ (N+2)^g) (hL : 0 < lanes) :
    Start.offset (head u r) q r n lanes ≤ (N+2)^degree q g := by
  have hpow : (N+2)^g ≤ (N+2)^(2*g+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hh : head u r ≤ (N+2)^(2*g+2) := by
    let a := (N+2)^g
    have ha : 1 ≤ a := Nat.pow_pos (by omega)
    have hm : 1*a ≤ a*a := Nat.mul_le_mul_right a ha
    have hx : a ≤ a*a := by omega
    have h₂ : 4 ≤ (N+2)^2 := Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2
    calc
      head u r ≤ a+a*(a+1) := Nat.add_le_add hu (Nat.mul_le_mul (hrn.trans hn)
        (Nat.succ_le_succ (hrn.trans hn)))
      _ ≤ a*a*4 := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ a*a*(N+2)^2 := Nat.mul_le_mul_left _ h₂
      _ = _ := by unfold a; rw [← pow_two,← pow_mul,← pow_add,Nat.mul_comm g 2]
  exact Start.arena (hn.trans hpow) hrn hh hL q

theorem charge (q : ℕ) (hr : 0 < r) (hn : 0 < n) (hL : 0 < lanes) :
    ticks q r n lanes + 1 ≤ (72+20*q+4*FieldInit.span q)*(r*n) := by
  have h := Start.ticks_le q hr hn hL
  have extra := Nat.mul_le_mul_left (12+4*FieldInit.span q) (Nat.mul_pos hr hn)
  rw [Nat.mul_one] at extra
  unfold ticks
  rw [show 72+20*q+4*FieldInit.span q = 60+20*q+(12+4*FieldInit.span q) by omega,
    Nat.add_mul (60+20*q)]
  omega

/-- The only memory input is the row-major scalar dictionary. Inactive
updates, the two staging vectors, and the product lease need no prefill. -/
theorem compiled (enc : F ≃ Fin q) (g : ℕ) :
    ∃ cw : ℕ, 0 < cw ∧ ∀ N b r n lanes src u : ℕ, ∀ C : Cache F r n,
      wordBits cw N ≤ b → 0 < r → r ≤ n → n ≤ (N+2)^g → u ≤ (N+2)^g →
      src+r*n ≤ u → C.history.length = 0 → ∀ (hL : 0 < lanes) (hb : lanes ≤ b),
      legalCode b (compile (boot enc)) ∧
      Start.offset (head u r) q r n lanes ≤ (N+2)^degree q g ∧
      ∀ s : State b, Start.Args s src u r n lanes →
        (∀ i j, s.mem (word b (src+i.val*n+j.val)) = Word.enc enc b (C.base i j)) →
        ∃ t, Exec (boot enc) s (ticks q r n lanes) t ∧
          RAM.run (compile (boot enc)) (ticks q r n lanes+1) (word b 0) s = some t ∧
          ticks q r n lanes+1 ≤ (72+20*q+4*FieldInit.span q)*(r*n) ∧
          (∀ a : Word b, a.val < Start.address (head u r) q r n ∨
            table u q r n lanes+FieldInit.span q ≤ a.val → t.mem a = s.mem a) ∧
          Ready enc C t hL hb u ∧ t.reg 251 = word b n ∧ t.reg 252 = word b lanes := by
  let cw := RankOne.factor q (degree q g) (compile (boot enc))
  refine ⟨cw,by unfold cw RankOne.factor; omega,?_⟩
  intro N b r n lanes src u C hw hr hrn hn hu sep hempty hL hb
  obtain ⟨hLegal,_,hbig⟩ := RankOne.enough q (degree q g) N (compile (boot enc))
  have legal := DriveWidth.legal_up hw hLegal
  have fit := hbig.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have h₁ := extent (q:=q) hrn hn hu hL
  have h₂ := h₁.trans_lt ((Nat.pow_le_pow_right (by omega)
    (show degree q g ≤ degree q g+3+1 by omega)).trans_lt fit)
  have h₃ : n < 2^b := hn.trans_lt ((Nat.pow_le_pow_right (by omega)
    (by unfold degree Start.degree; omega)).trans_lt fit)
  refine ⟨legal,h₁,?_⟩
  intro s A M
  obtain ⟨v,hv,hf,H⟩ := Start.resident (reserve_args A) M hempty
    (sep.trans (Nat.le_add_right _ _)) hr h₃ (hrn.trans_lt h₃) hL hb h₂
  obtain ⟨t,he,hg,R⟩ := install H h₂ hempty
  have hrun : Exec (boot enc) s (ticks q r n lanes) t :=
    .seq (block_exec _ _) (.seq hv he)
  have hspan := legal.1
  rw [compile_length] at hspan
  refine ⟨t,hrun,hrun.run_compile (by omega),charge _ hr (hr.trans_le hrn) hL,?_,R,?_,?_⟩
  case refine_2 =>
    rw [Rows.saved he _ (init_saves enc _ (by decide)), Rows.saved hv _ rfl]
    exact A.cols
  case refine_3 =>
    rw [Rows.saved he _ (init_saves enc _ (by decide)), Rows.saved hv _ rfl]
    exact A.lanes
  intro a ha
  have ht : Start.address (head u r) q r n+r*Rows.stride n q lanes ≤ table u q r n lanes := by
    unfold table Start.scratch
    rw [Nat.succ_mul]
    omega
  exact (hg a (by omega)).trans (hf a (by omega))

end WMI.PivotCache.Mirror
