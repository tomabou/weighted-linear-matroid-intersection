import WMI.PackedImage
import WMI.PackedWalk
import Mathlib.Data.List.OfFn

/-!
# Read one live lane of a resident packed symbol
The packet base, packet number, word stride and desired lane are runtime
registers. The machine extracts a scalar field symbol from the q planes
using exactly 4+7q instructions, with no writes to memory. This is a
scalar-control primitive, not a substitute for batched packed columns.
-/
namespace WMI.Packed.Peek
open WMI.RAM WMI.Packed.Walk

variable {F : Type} {b q p j d : ℕ} {s : State b} (enc : F ≃ Fin q)

structure Input (s : State b) (p j d : ℕ) (i : Fin b) : Prop where
  base : s.reg 230 = word b p
  packet : s.reg 231 = word b j
  stride : s.reg 232 = word b d
  lane : s.reg 233 = word b i.val

def setup : List Op :=
  [.lit 234 0,.lit 235 1,.alu .mul 238 231 232,.alu .add 238 230 238]

def readPlane (k : ℕ) : List Op :=
  [.lit 237 k,.alu .add 236 238 237,.load 236 236,.alu .shr 236 236 233,
   .alu .band 236 235 236,.alu .mul 236 236 237,.alu .add 234 234 236]

def walk (q : ℕ) : List Op := (List.finRange q).flatMap (fun k => readPlane k.val)
def code (q : ℕ) : Cmd := .seq (block setup) (block (walk q))

private theorem extract (x : Word b) (i : Fin b) :
    Bin.eval .band (word b 1) (Bin.eval .shr x (word b i.val)) =
      word b ((x.val.testBit i.val).toNat) := by
  have hb : b < 2^b := Nat.lt_two_pow_self
  have hi : i.val < 2^b := i.isLt.trans hb
  have h₁ : 1 < 2^b := by omega
  have hx : x.val >>> i.val < 2^b := (Nat.shiftRight_le _ _).trans_lt x.isLt
  rw [show Bin.eval .shr x (word b i.val) = word b (x.val >>> i.val) by
    rw [Bin.eval,word_exact hi,ite_eq_left i.isLt]]
  rw [Bin.eval,word_exact h₁,word_exact hx,Nat.one_and_eq_mod_two]
  have he := Nat.testBit_shiftRight (i:=i.val) (j:=0) x.val
  rw [Nat.add_zero,Nat.testBit_zero] at he
  rw [← he]
  rcases Nat.mod_two_eq_zero_or_one (x.val >>> i.val) with h | h <;> simp [h]

structure Cursor (s : State b) (p : ℕ) (i : Fin b) (acc : ℕ) : Prop where
  addr : s.reg 238 = word b p
  lane : s.reg 233 = word b i.val
  sum : s.reg 234 = word b acc
  one : s.reg 235 = word b 1

private theorem slot_bit {i : Fin b} {x : F}
    (h : Enc (Image.codec enc) s (word b p) i x) (k : Fin q) :
    ((s.mem (word b (p+k.val))).val.testBit i.val).toNat =
      if k = enc x then 1 else 0 := by
  have h' := h (enc.symm k)
  change (s.mem (slot (Image.codec enc) (word b p) (enc.symm k))).val.testBit i.val = true ↔ _ at h'
  rw [show slot (Image.codec enc) (word b p) (enc.symm k) = word b (p+k.val) by
    change Bin.eval .add (word b p) (word b (enc (enc.symm k)).val) = _
    rw [enc.apply_symm_apply,wAdd]] at h'
  have hEq : enc.symm k = x ↔ k=enc x := ⟨fun he => by rw [← he,enc.apply_symm_apply],
    fun he => by rw [he,enc.symm_apply_apply]⟩
  rw [hEq] at h'
  by_cases hk : k=enc x
  · rw [ite_eq_left hk,h'.mpr hk]
    rfl
  · rw [ite_eq_right hk]
    have hh : (s.mem (word b (p+k.val))).val.testBit i.val = false :=
      Bool.eq_false_iff.mpr (hk ∘ h'.mp)
    rw [hh]
    rfl

private theorem accum {i : Fin b} {x : F} {acc : ℕ} (C : Cursor s p i acc)
    (H : Enc (Image.codec enc) s (word b p) i x) (k : Fin q) :
    let t := execute (readPlane k.val) s
    Cursor t p i (acc+(if k=enc x then k.val else 0)) ∧ t.mem = s.mem := by
  intro t
  let data := s.mem (Bin.eval .add (s.reg 238) (word b k.val))
  have hv : Bin.eval .band (s.reg 235) (Bin.eval .shr data (s.reg 233)) =
      word b (if k=enc x then 1 else 0) := by
    rw [C.one,C.lane,extract]
    unfold data
    rw [C.addr,wAdd,slot_bit enc H k]
  refine ⟨⟨C.addr,C.lane,?_,C.one⟩,rfl⟩
  change Bin.eval .add (s.reg 234)
    (Bin.eval .mul (Bin.eval .band (s.reg 235) (Bin.eval .shr data (s.reg 233))) (word b k.val)) = _
  rw [C.sum,hv,wMul,wAdd]
  by_cases h : k=enc x <;> simp [h]

private theorem reads {i : Fin b} {x : F} {acc : ℕ} (C : Cursor s p i acc)
    (H : Enc (Image.codec enc) s (word b p) i x) (ks : List (Fin q)) :
    let t := execute (ks.flatMap (fun k => readPlane k.val)) s
    Cursor t p i (acc+(ks.map fun k => if k=enc x then k.val else 0).sum) ∧ t.mem = s.mem := by
  induction ks generalizing s acc with
  | nil => exact ⟨C,rfl⟩
  | cons k ks ih =>
    simp only [List.flatMap_cons,execute_append,List.map_cons,List.sum_cons]
    obtain ⟨ht,hm⟩ := accum enc C H k
    have H' : Enc (Image.codec enc) (execute (readPlane k.val) s) (word b p) i x := by
      intro z
      unfold hit
      rw [hm]
      exact H z
    obtain ⟨ht',hm'⟩ := ih ht H'
    rw [← Nat.add_assoc]
    exact ⟨ht',hm'.trans hm⟩

private theorem length (ks : List (Fin q)) :
    (ks.flatMap (fun k => readPlane k.val)).length = 7*ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,ih]
    simp [readPlane,Nat.add_comm]

/-- Decode one requested lane without reading, decoding or repacking any
other scalar cell. Bounds ensure the requested physical plane cell fits;
the bits in all other lanes are unconstrained. -/
theorem peek_exec {i : Fin b} (A : Input s p j d i) {x : F}
    (H : Enc (Image.codec enc) s (word b (p+j*d)) i x)
    (fit : p+j*d+q ≤ 2^b) :
    ∃ t, Exec (code q) s (4+7*q) t ∧ t.reg 234 = word b (enc x).val ∧ t.mem = s.mem ∧
      (t.reg 238).val = p+j*d := by
  let v := execute setup s
  have hAddr : v.reg 238 = word b (p+j*d) := by
    change Bin.eval .add (s.reg 230) (Bin.eval .mul (s.reg 231) (s.reg 232)) = _
    rw [A.base,A.packet,A.stride,wMul,wAdd]
  have cursor : Cursor v (p+j*d) i 0 := ⟨hAddr,A.lane,rfl,rfl⟩
  obtain ⟨hT,hM⟩ := reads enc cursor H (List.finRange q)
  let t := execute (walk q) v
  have hs : ((List.finRange q).map (fun k => if k=enc x then k.val else 0)).sum = (enc x).val := by
    rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
    simp
  have hExact : (t.reg 238).val = p+j*d := by
    rw [show t.reg 238 = word b (p+j*d) from hT.addr,word_exact (by have := (enc x).isLt; omega)]
  refine ⟨t,?_,by simpa only [t,walk,hs,Nat.zero_add] using hT.sum,hM,hExact⟩
  have he : Exec (code q) s (setup.length+(walk q).length) t :=
    .seq (block_exec _ _) (block_exec _ _)
  simpa only [setup,walk,length,List.length_finRange,List.length_cons,List.length_nil] using he

private theorem savesFlat {α : Type} (z : Reg) (xs : List α) (fn : α → List Op)
    (h : ∀ x, Rows.saves z (block (fn x)) = true) :
    Rows.saves z (block (xs.flatMap fn)) = true := by
  have app (u v : List Op) :
      Rows.saves z (block (u++v)) = (Rows.saves z (block u) && Rows.saves z (block v)) := by
    induction u with
    | nil => simp [block,Rows.saves]
    | cons u us ih => simp [block,Rows.saves,ih,Bool.and_assoc]
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [app,h,ih]

/-- Only the return register and four scratch registers are overwritten. -/
theorem saves (q : ℕ) (z : Reg) (h : z.val < 234 ∨ 238 < z.val) :
    Rows.saves z (code q) = true := by
  have hn (w : Reg) (hw : 234 ≤ w.val ∧ w.val ≤ 238) : z ≠ w := by intro e; rw [e] at h; omega
  have hw : Rows.saves z (block (walk q)) = true := savesFlat _ _ _ fun k => by
    simp [readPlane,block,Rows.saves,Rows.silent,hn 234 (by decide),hn 236 (by decide),hn 237 (by decide)]
  simp [code,setup,block,Rows.saves,Rows.silent,hn 234 (by decide),hn 235 (by decide),hn 238 (by decide),hw]

end WMI.Packed.Peek

