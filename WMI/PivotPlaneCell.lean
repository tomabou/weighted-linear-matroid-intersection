import WMI.PivotStrideCopy
import WMI.PackedImage

/-!
# One in-place packed dictionary update
A constant-size scratch plane block makes generic finite-field addition
safe in place. There is one field addition and one constant-size copy per
packed word cell, independent of the number of live lanes.
-/
namespace WMI.PivotCache.PlaneCell
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Packed.Load
variable {F : Type} [Semiring F] {b q dst src scratch : ℕ}
variable {s t : State b} (enc : F ≃ Fin q)

def setup : List Op := [.mov 0 148,.mov 1 149,.mov 2 146]
def packCopy (q : ℕ) : List Op := [.mov 155 146,.mov 156 148,.lit 157 1,.lit 158 q]

def code : Cmd :=
  .seq (block setup) (.seq (block (Packed.code (Image.codec enc) (·+·)))
    (.seq (block (packCopy q)) StrideCopy.code))

def charge (c : Codec F) := 8+Tape.cost c+7*c.symbols.length

structure Ready (s : State b) (dst src scratch : ℕ) : Prop where
  left : s.reg 148 = word b dst
  right : s.reg 149 = word b src
  temp : s.reg 146 = word b scratch

def Apart (a d n : ℕ) : Prop := a+n ≤ d ∨ d+n ≤ a

def Frame (s t : State b) (dst scratch size tempSize : ℕ) : Prop :=
  ∀ a : Word b, (a.val<dst ∨ dst+size≤a.val) →
    (a.val<scratch ∨ scratch+tempSize≤a.val) → t.mem a = s.mem a

private theorem block_append (z : Reg) (l r : List Op) :
    Rows.saves z (block (l++r)) = (Rows.saves z (block l) && Rows.saves z (block r)) := by
  induction l with
  | nil => simp [block,Rows.saves]
  | cons x l ih => simp [block,Rows.saves,ih,Bool.and_assoc]

private theorem flat_saves {α : Type} (z : Reg) (xs : List α) (f : α → List Op)
    (hf : ∀ a, Rows.saves z (block (f a)) = true) :
    Rows.saves z (block (xs.flatMap f)) = true := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [block_append,hf,ih]

omit [Semiring F] in
theorem packed_saves (c : Codec F) (f : F → F → F) (z : Reg) (h : 6 ≤ z.val) :
    Rows.saves z (block (Packed.code c f)) = true := by
  have h₀ : z ≠ 3 := by intro e; rw [e] at h; omega
  have h₁ : z ≠ 4 := by intro e; rw [e] at h; omega
  have h₂ : z ≠ 5 := by intro e; rw [e] at h; omega
  rw [Packed.code,block_append,flat_saves z _ (clear c) (fun x => by
    simp [clear,block,Rows.saves,Rows.silent,h₀,h₁]),
    flat_saves z _ (fire c f) (fun p => by
    simp [fire,block,Rows.saves,Rows.silent,h₀,h₁,h₂])]
  rfl

theorem saves (z : Reg) (h : 6 ≤ z.val) (hz : z.val<155 ∨ 159<z.val) :
    Rows.saves z (code enc) = true := by
  have hn (a : Reg) (ha : 155 ≤ a.val ∧ a.val ≤ 159) : z≠a := by intro he; rw [he] at hz; omega
  have h0 : z ≠ 0 := by intro e; rw [e] at h; omega
  have h1 : z ≠ 1 := by intro e; rw [e] at h; omega
  have h2 : z ≠ 2 := by intro e; rw [e] at h; omega
  simp [code,setup,packCopy,StrideCopy.code,StrideCopy.body,block,Rows.saves,Rows.silent,
    h0,h1,h2,hn 155 (by decide),hn 156 (by decide),hn 157 (by decide),hn 158 (by decide),hn 159 (by decide),
    packed_saves _ _ z h]

omit [Semiring F] in
private theorem slot_at (x : F) (p : ℕ) :
    slot (Image.codec enc) (word b p) x = word b (p+(enc x).val) := by
  exact wAdd _ _

omit [Semiring F] in
private theorem slot_apart {l r : ℕ} (hL : l+q ≤ 2^b) (hR : r+q ≤ 2^b)
    (h : Apart l r q) (x y : F) :
    slot (Image.codec enc) (word b l) x ≠ slot (Image.codec enc) (word b r) y := by
  rw [slot_at,slot_at]
  intro he
  have h' := congrArg Fin.val he
  have hx := (enc x).isLt
  have hy := (enc y).isLt
  rw [word_exact (by omega),word_exact (by omega)] at h'
  unfold Apart at h
  omega

theorem applyCell (H : Ready s dst src scratch) (hq : q < 2^b)
    (hd : dst+q ≤ 2^b) (hs : src+q ≤ 2^b) (ht : scratch+q ≤ 2^b)
    (sepD : Apart dst scratch q) (sepS : Apart src scratch q) :
    ∃ t, Exec (code enc) s (charge (Image.codec enc)) t ∧ Frame s t dst scratch q q ∧
      ∀ (i : Fin b) (x y : F),
        Enc (Image.codec enc) s (word b dst) i x →
        Enc (Image.codec enc) s (word b src) i y →
        Enc (Image.codec enc) t (word b dst) i (x+y) := by
  let v := execute setup s
  let c := Image.codec enc
  have hABI : ABI c v (word b dst) (word b src) (word b scratch) := ⟨H.left,H.right,H.temp,by
    intro x y he
    rw [slot_at,slot_at] at he
    have he' := congrArg Fin.val he
    have hx := (enc x).isLt
    have hy := (enc y).isLt
    rw [word_exact (by omega),word_exact (by omega)] at he'
    exact enc.injective (Fin.ext (by omega)),slot_apart enc hd ht sepD,slot_apart enc hs ht sepS⟩
  obtain ⟨he,_,hf,hres⟩ := Packed.run (·+·) hABI
  let u := execute (Packed.code c (·+·)) v
  let w := execute (packCopy q) u
  have hR : StrideCopy.Ready w scratch dst q :=
    ⟨(Rows.saved he 146 (packed_saves _ _ _ (by decide))).trans H.temp,
      (Rows.saved he 148 (packed_saves _ _ _ (by decide))).trans H.left,rfl,rfl⟩
  obtain ⟨t,ec,hc,_⟩ := StrideCopy.copy_exec hR ht hd hq (by
    unfold Apart at sepD
    omega)
  have hex : Exec (code enc) s (charge c) t := by
    have e : Exec (code enc) s
      (setup.length+(Tape.cost c+((packCopy q).length+(1+7*q)))) t :=
      .seq (block_exec _ _) (.seq he (.seq (block_exec _ _) ec))
    convert e using 1
    unfold charge
    rw [show c.symbols.length=q from Image.codec_len enc]
    change 8+Tape.cost c+7*q=3+(Tape.cost c+(4+(1+7*q)))
    omega
  refine ⟨t,hex,?_,?_⟩
  · intro p h₁ h₂
    rw [hc.frame p h₁]
    change u.mem p = s.mem p
    apply hf p
    intro x eq
    rw [eq,slot_at,word_exact (by have := (enc x).isLt; omega)] at h₂
    have := (enc x).isLt
    omega
  · intro i x y hx hy k
    unfold hit
    rw [slot_at,hc.values _ (enc k).isLt]
    change (u.mem (word b (scratch+(enc k).val))).val.testBit i.val = true ↔ k=x+y
    exact (slot_at enc k scratch) ▸ (hres i x y hx hy k)

end WMI.PivotCache.PlaneCell

