import WMI.PivotPlaneCell

/-!
# One resident packed factor correction
The same q-plane word block carries an arbitrary number of active field
lanes. This is a multiply-add into a mutable accumulator via two distinct
q-word scratch banks, with a physical frame and exact scalar clock.
-/
namespace WMI.PivotCache.PlaneTerm
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneCell
variable {F : Type} [Field F] {b q ul vr acc mulTmp addTmp : ℕ}
variable {s t : State b} (enc : F ≃ Fin q)

def mulSetup : List Op := [.mov 0 184,.mov 1 185,.mov 2 181]
def addSetup : List Op := [.mov 148 180,.mov 149 181,.mov 146 182]

def code : Cmd :=
  .seq (block mulSetup) (.seq (block (Packed.code (Image.codec enc) (·*·)))
    (.seq (block addSetup) (PlaneCell.code enc)))

def ticks (q : ℕ) := 14+15*q+24*q*q

structure Ready (s : State b) (ul vr acc mulTmp addTmp : ℕ) : Prop where
  u : s.reg 184 = word b ul
  v : s.reg 185 = word b vr
  acc : s.reg 180 = word b acc
  prod : s.reg 181 = word b mulTmp
  sum : s.reg 182 = word b addTmp

structure Fits (b q ul vr acc mulTmp addTmp : ℕ) : Prop where
  qfit : q < 2^b
  ufit : ul+q ≤ 2^b
  vfit : vr+q ≤ 2^b
  accfit : acc+q ≤ 2^b
  mfit : mulTmp+q ≤ 2^b
  afit : addTmp+q ≤ 2^b
  um : Apart ul mulTmp q
  vm : Apart vr mulTmp q
  cm : Apart acc mulTmp q
  ca : Apart acc addTmp q
  ma : Apart mulTmp addTmp q

def Outside (wordAddr : Word b) (base len : ℕ) : Prop :=
  wordAddr.val<base ∨ base+len≤wordAddr.val

def Frame (s t : State b) (acc mulTmp addTmp q : ℕ) : Prop :=
  ∀ a : Word b, Outside a acc q → Outside a mulTmp q → Outside a addTmp q → t.mem a=s.mem a

omit [Field F] in
theorem slots (p : ℕ) (x : F) :
    slot (Image.codec enc) (word b p) x = word b (p+(enc x).val) := by
  exact wAdd _ _

omit [Field F] in
theorem apart_slot {p s' : ℕ} (hp : p+q≤2^b) (hs : s'+q≤2^b)
    (hApart : Apart p s' q) (x y : F) :
    slot (Image.codec enc) (word b p) x ≠ slot (Image.codec enc) (word b s') y := by
  rw [slots,slots]
  intro h
  have hx := (enc x).isLt
  have hy := (enc y).isLt
  have he := congrArg Fin.val h
  unfold Apart at hApart
  rw [word_exact (by omega),word_exact (by omega)] at he
  omega

omit [Field F] in
theorem enc_keep {base : ℕ} (hbase : base+q ≤ 2^b)
    (keep : ∀ a : Word b, base≤a.val → a.val<base+q → t.mem a=s.mem a)
    {i : Fin b} {x : F} (H : Enc (Image.codec enc) s (word b base) i x) :
    Enc (Image.codec enc) t (word b base) i x := by
  intro z
  have hz := (enc z).isLt
  unfold hit
  rw [keep _ (by rw [slots,word_exact (by omega)]; omega)
    (by rw [slots,word_exact (by omega)]; omega)]
  exact H z

theorem saves (z : Reg) (h : 160 ≤ z.val) : Rows.saves z (code enc) = true := by
  have hn (a : Reg) (ha : a.val < 160) : z ≠ a := by intro e; subst a; omega
  simp [code,mulSetup,addSetup,block,Rows.saves,Rows.silent,
    PlaneCell.saves enc z (by omega) (by omega),packed_saves _ _ z (by omega),
    hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),hn 146 (by decide),hn 148 (by decide),hn 149 (by decide)]

theorem term_exec (H : Ready s ul vr acc mulTmp addTmp)
    (B : Fits b q ul vr acc mulTmp addTmp) :
    ∃ t, Exec (code enc) s (ticks q) t ∧ Frame s t acc mulTmp addTmp q ∧
      ∀ (i : Fin b) (x y old : F),
        Enc (Image.codec enc) s (word b ul) i x →
        Enc (Image.codec enc) s (word b vr) i y →
        Enc (Image.codec enc) s (word b acc) i old →
        Enc (Image.codec enc) t (word b acc) i (old+x*y) := by
  let v := execute mulSetup s
  let c := Image.codec enc
  have ABI' : ABI c v (word b ul) (word b vr) (word b mulTmp) := ⟨H.u,H.v,H.prod,by
    intro x y h
    rw [slots,slots] at h
    have eq := congrArg Fin.val h
    have hx := (enc x).isLt
    have hy := (enc y).isLt
    have hfit := B.mfit
    rw [word_exact (by omega),word_exact (by omega)] at eq
    exact enc.injective (Fin.ext (by omega)),
    apart_slot enc B.ufit B.mfit B.um,apart_slot enc B.vfit B.mfit B.vm⟩
  obtain ⟨hm,_,hM,mulOut⟩ := Packed.run (·*·) ABI'
  let u := execute (Packed.code c (·*·)) v
  let w := execute addSetup u
  have hA : PlaneCell.Ready w acc mulTmp addTmp :=
    ⟨(Rows.saved hm 180 (packed_saves _ _ _ (by decide))).trans H.acc,
      (Rows.saved hm 181 (packed_saves _ _ _ (by decide))).trans H.prod,
      (Rows.saved hm 182 (packed_saves _ _ _ (by decide))).trans H.sum⟩
  obtain ⟨t,he,hF,addOut⟩ := applyCell enc hA B.qfit B.accfit B.mfit B.afit B.ca B.ma
  have hex : Exec (code enc) s (ticks q) t := by
    rw [show ticks q = mulSetup.length+(Tape.cost c+(addSetup.length+charge c)) by
      unfold ticks charge c Tape.cost
      simp only [mulSetup,addSetup,List.length_cons,List.length_nil,Image.codec_len]
      ring]
    exact .seq (block_exec _ _) (.seq hm (.seq (block_exec _ _) he))
  have same (a : Word b) (hA : Outside a mulTmp q) : w.mem a=s.mem a := by
    apply hM
    intro x e
    unfold Outside at hA
    rw [e,slots,word_exact (by have := B.mfit; have := (enc x).isLt; omega)] at hA
    have := (enc x).isLt
    omega
  refine ⟨t,hex,fun a ha hm' hd => (hF a ha hd).trans (same a hm'),?_⟩
  intro i x y old hx hy ho
  have oldW := enc_keep enc (s:=s) (t:=w) B.accfit
    (fun a h₀ h₁ => same a (by have := B.cm; unfold Apart Outside at *; omega)) ho
  exact addOut i old (x*y) oldW (mulOut i x y hx hy)

end WMI.PivotCache.PlaneTerm

