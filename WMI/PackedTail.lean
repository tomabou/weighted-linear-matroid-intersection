import WMI.PackedImage
import WMI.PackedWalk

/-!
# Canonical zero padding in the final packet of a resident factor

The tail is a packed bit mask computed from two runtime lane counts.
Zero means the fixed field element zero, not natural symbol 0. This
program touches only the q planes of the final packet; active lanes and
all memory outside that packet are unchanged. It executes no lane loop.
-/
namespace WMI.Packed.Tail
open WMI.RAM WMI.Packed.Walk WMI.Packed.Load

variable {F : Type} [Zero F] {b q base valid L : ℕ} {s : State b}
variable (enc : F ≃ Fin q)

structure Input (s : State b) (base valid L : ℕ) : Prop where
  ptr : s.reg 239 = word b base
  valid : s.reg 240 = word b valid
  lanes : s.reg 241 = word b L

def setup : List Op :=
  [.lit 242 1,.lit 243 0,.alu .shl 244 242 240,.alu .sub 244 244 242,
   .alu .shl 245 242 241,.alu .sub 245 245 242,.alu .bxor 246 244 245,
   .alu .sub 247 243 242,.alu .bxor 247 247 246]

def plane (z : Fin q) : List Op :=
  [.lit 250 z.val,.alu .add 248 239 250,.load 249 248,.alu .band 249 249 247,
    if z = enc 0 then .alu .bor 249 249 246 else .mov 249 249,
    .store 248 249]

def clean : List Op := (List.finRange q).flatMap (plane enc)
def code : Cmd := .seq (block setup) (block (clean enc))

private theorem lower {k : ℕ} (hb : 0<b) (hk : k≤b) :
    Bin.eval .sub (Bin.eval .shl (word b 1) (word b k)) (word b 1) =
      word b (2^k-1) := by
  have ht : 1 < 2^b := by have : b < 2^b := Nat.lt_two_pow_self; omega
  have hk' : k < 2^b := hk.trans_lt Nat.lt_two_pow_self
  by_cases hc : k<b
  · rw [show Bin.eval .shl (word b 1) (word b k) = word b (2^k) by
      rw [Bin.eval,word_exact hk',word_exact ht,ite_eq_left hc,Nat.one_shiftLeft]]
    rw [wSub (Nat.pow_lt_pow_right (by decide) hc) (Nat.one_le_pow _ _ (by decide))]
  · have hEq : k=b := by omega
    subst k
    rw [show Bin.eval .shl (word b 1) (word b b) = word b 0 by
      rw [Bin.eval,word_exact Nat.lt_two_pow_self,ite_eq_right (Nat.lt_irrefl _)]]
    rw [Bin.eval,word_exact (by omega : 0<2^b),word_exact ht,Nat.zero_add]

private def tm (b valid L : ℕ) : Word b :=
  Bin.eval .bxor (word b (2^valid-1)) (word b (2^L-1))

private def km (b valid L : ℕ) : Word b :=
  Bin.eval .bxor (word b (2^b-1)) (tm b valid L)

private theorem and_bit (x y : Word b) (i : Fin b) :
    (Bin.eval .band x y).val.testBit i.val = (x.val.testBit i.val && y.val.testBit i.val) := by
  simp only [Bin.eval,word_val,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_and]

private theorem or_bit (x y : Word b) (i : Fin b) :
    (Bin.eval .bor x y).val.testBit i.val = (x.val.testBit i.val || y.val.testBit i.val) := by
  simp only [Bin.eval,word_val,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_or]

private theorem xor_bit (x y : Word b) (i : Fin b) :
    (Bin.eval .bxor x y).val.testBit i.val = (x.val.testBit i.val ^^ y.val.testBit i.val) := by
  simp only [Bin.eval,word_val,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_xor]

private theorem lower_bit (i : Fin b) {j : ℕ} (hj : j≤b) :
    (word b (2^j-1)).val.testBit i.val=decide (i.val<j) := by
  have hp := Nat.pow_le_pow_right (show 0<2 by decide) hj
  have h' : 0 < 2^j := Nat.pow_pos (by decide)
  rw [word_exact (by omega),Nat.testBit_two_pow_sub_one]

private theorem tm_bit (i : Fin b) (h : valid≤L) (hL : L≤b) :
    (tm b valid L).val.testBit i.val = decide (valid≤i.val ∧ i.val<L) := by
  rw [tm,xor_bit,lower_bit i (h.trans hL),lower_bit i hL]
  by_cases h₀ : i.val < valid
  · have h₁ : i.val<L := by omega
    simp [h₀,h₁,show ¬valid≤i.val by omega]
  · have h' : valid≤i.val := by omega
    simp [h₀,h']

private theorem km_bit (i : Fin b) :
    (km b valid L).val.testBit i.val = !(tm b valid L).val.testBit i.val := by
  rw [km,xor_bit,lower_bit i (Nat.le_refl b),decide_eq_true i.isLt]
  cases (tm b valid L).val.testBit i.val <;> rfl

structure Ready (s : State b) (base valid L : ℕ) : Prop where
  ptr : s.reg 239 = word b base
  mask : s.reg 246 = tm b valid L
  keep : s.reg 247 = km b valid L

def fix (b valid L : ℕ) (z : Fin q) (old : Word b) : Word b :=
  let kept := Bin.eval .band old (km b valid L)
  if z = enc 0 then Bin.eval .bor kept (tm b valid L) else kept

private theorem fix_bit (z : Fin q) (old : Word b) (i : Fin b) (h : valid≤L) (hL : L≤b) :
    (fix enc b valid L z old).val.testBit i.val =
      if valid≤i.val ∧ i.val<L then decide (z=enc 0) else old.val.testBit i.val := by
  unfold fix
  by_cases hz : z=enc 0
  · rw [ite_eq_left hz,or_bit,and_bit,km_bit,tm_bit i h hL]
    by_cases hi : valid≤i.val ∧ i.val<L <;> simp [hi,hz]
  · rw [ite_eq_right hz,and_bit,km_bit,tm_bit i h hL]
    by_cases hi : valid≤i.val ∧ i.val<L <;> simp [hi,hz]

private theorem plane_mem (H : Ready s base valid L) (z : Fin q) (a : Word b) :
    (execute (plane enc z) s).mem a =
      if a = word b (base+z.val) then fix enc b valid L z (s.mem a) else s.mem a := by
  let p := Bin.eval .add (s.reg 239) (word b z.val)
  by_cases hz : z=enc 0
  · simp only [plane,ite_eq_left hz]
    change (s.write p (Bin.eval .bor (Bin.eval .band (s.mem p) (s.reg 247)) (s.reg 246))).mem a = _
    unfold p
    rw [H.ptr,H.keep,H.mask,wAdd]
    by_cases ha : a=word b (base+z.val)
    · subst a; simp [fix,hz]
    · rw [State.write_ne _ _ ha,ite_eq_right ha]
  · simp only [plane,ite_eq_right hz]
    change (s.write p (Bin.eval .band (s.mem p) (s.reg 247))).mem a = _
    unfold p
    rw [H.ptr,H.keep,wAdd]
    by_cases ha : a=word b (base+z.val)
    · subst a; simp [fix,hz]
    · rw [State.write_ne _ _ ha,ite_eq_right ha]

private theorem plane_ready (H : Ready s base valid L) (z : Fin q) :
    Ready (execute (plane enc z) s) base valid L := by
  by_cases hz : z=enc 0
  · simp only [plane,ite_eq_left hz]
    exact ⟨H.ptr,H.mask,H.keep⟩
  · simp only [plane,ite_eq_right hz]
    exact ⟨H.ptr,H.mask,H.keep⟩

private theorem walk (H : Ready s base valid L) (fit : base+q≤2^b) (ks : List (Fin q))
    (nodup : ks.Nodup) :
    let t := execute (ks.flatMap (plane enc)) s
    Outside s t base q ∧
      ∀ z : Fin q, t.mem (word b (base+z.val)) =
        if z∈ks then fix enc b valid L z (s.mem (word b (base+z.val))) else s.mem (word b (base+z.val)) := by
  induction ks generalizing s with
  | nil => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp nodup
    simp only [List.flatMap_cons,execute_append]
    obtain ⟨hf,hh⟩ := ih (plane_ready enc H k) hnd
    have hk := k.isLt
    refine ⟨?_,?_⟩
    · intro a ha
      exact (hf a ha).trans (by
        rw [plane_mem enc H,ite_eq_right]
        intro eq
        rw [eq,word_exact (by omega)] at ha
        omega)
    · intro z
      rw [hh,plane_mem enc H]
      by_cases hz : z=k
      · subst z
        simp [hnot]
      have hn : word b (base+z.val) ≠ word b (base+k.val) := by
        intro eq
        have hEq := congrArg Fin.val eq
        have hz' := z.isLt
        rw [word_exact (by omega),word_exact (by omega)] at hEq
        exact hz (Fin.ext (by omega))
      simp [hn,hz]

private theorem plane_length (ks : List (Fin q)) :
    (ks.flatMap (plane enc)).length = 6*ks.length := by
  induction ks with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,ih]
    by_cases h : z=enc 0 <;> simp [plane,h,Nat.add_comm]

theorem exec (H : Input s base valid L) (h : valid≤L) (hL : L≤b) (hl : 0<L)
    (fit : base+q≤2^b) :
    ∃ t, Exec (code enc) s (9+6*q) t ∧ Outside s t base q ∧
      (∀ i : Fin b, i.val<valid → ∀ x,
        Enc (Image.codec enc) s (word b base) i x → Enc (Image.codec enc) t (word b base) i x) ∧
      (∀ i : Fin b, valid≤i.val → i.val<L → Enc (Image.codec enc) t (word b base) i 0) := by
  let u := execute setup s
  have hb : 0<b := by omega
  have hMask : u.reg 246=tm b valid L := by
    change Bin.eval .bxor
      (Bin.eval .sub (Bin.eval .shl (word b 1) (s.reg 240)) (word b 1))
      (Bin.eval .sub (Bin.eval .shl (word b 1) (s.reg 241)) (word b 1)) = _
    rw [H.valid,H.lanes,lower hb (h.trans hL),lower hb hL]
    rfl
  have hKeep : u.reg 247=km b valid L := by
    change Bin.eval .bxor (Bin.eval .sub (word b 0) (word b 1)) (u.reg 246) = _
    rw [hMask]
    have oneFit : 1<2^b := by have : b < 2^b := Nat.lt_two_pow_self; omega
    rw [show Bin.eval .sub (word b 0) (word b 1) = word b (2^b-1) by
      rw [Bin.eval,word_exact (by omega : 0<2^b),word_exact oneFit,Nat.zero_add]]
    rfl
  have hR : Ready u base valid L := ⟨H.ptr,hMask,hKeep⟩
  obtain ⟨hf,he⟩ := walk enc hR fit (List.finRange q) (List.nodup_finRange q)
  let t := execute (clean enc) u
  have read (z : F) : t.mem (slot (Image.codec enc) (word b base) z) =
      fix enc b valid L (enc z) (s.mem (slot (Image.codec enc) (word b base) z)) := by
    rw [show slot (Image.codec enc) (word b base) z=word b (base+(enc z).val) from wAdd _ _]
    have h' := he (enc z)
    rw [ite_eq_left (List.mem_finRange _)] at h'
    exact h'
  have hx : Exec (code enc) s (9+6*q) t := by
    rw [show 9+6*q=setup.length+(clean enc).length by
      simp only [setup,clean,List.length_cons,List.length_nil,plane_length,List.length_finRange]]
    exact .seq (block_exec _ _) (block_exec _ _)
  refine ⟨t,hx,hf,?_,?_⟩
  · intro i hi x hX z
    unfold hit
    rw [read,fix_bit enc _ _ _ h hL,ite_eq_right (by omega)]
    exact hX z
  · intro i hi hl' z
    unfold hit
    rw [read,fix_bit enc _ _ _ h hL,ite_eq_left ⟨hi,hl'⟩]
    simp

private theorem saves_flat {α : Type} (z : Reg) (xs : List α) (f : α → List Op)
    (hf : ∀ a, Rows.saves z (block (f a)) = true) :
    Rows.saves z (block (xs.flatMap f)) = true := by
  have app (u v : List Op) : Rows.saves z (block (u++v)) =
      (Rows.saves z (block u) && Rows.saves z (block v)) := by
    induction u with
    | nil => simp [block,Rows.saves]
    | cons a as ih => simp [block,Rows.saves,ih,Bool.and_assoc]
  induction xs with
  | nil => rfl
  | cons a as ih => simp [app,hf,ih]

theorem saves (z : Reg) (hz : z.val<242 ∨ 250<z.val) :
    Rows.saves z (code enc) = true := by
  have hn (a : Reg) (ha : 242 ≤ a.val ∧ a.val ≤ 250) : z ≠ a := by
    intro e; rw [e] at hz; omega
  have hP : Rows.saves z (block (clean enc)) = true := saves_flat _ _ _ (fun k => by
    by_cases hh : k=enc 0 <;> simp [plane,block,Rows.saves,Rows.silent,hh,
      hn 248 (by decide),hn 249 (by decide),hn 250 (by decide)])
  simp [code,setup,block,Rows.saves,Rows.silent,hn 242 (by decide),hn 243 (by decide),
    hn 244 (by decide),hn 245 (by decide),hn 246 (by decide),hn 247 (by decide),hP]

end WMI.Packed.Tail

