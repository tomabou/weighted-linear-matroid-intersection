import WMI.StepTransposeBit
import WMI.PivotCrossReverse
import WMI.PackedSliceRadix

/-! Append one native dual factor column: V is already written as a packed
row by the pivot. Each destination row updates only the current term's bit,
using q one-hot planes. Neither historical bits nor lane padding are read as
field values. -/
namespace WMI.PivotCache.ReverseV
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] {b q r n H p d srcBit dstBit : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {s t : State b} {hb : 2^H≤b}

abbrev stride (r q H : ℕ) := Rows.stride (r+1) q (2^H)

def Image (e : F ≃ Fin q) (C : Cache F r n) (s : State b) (base : ℕ) (H : ℕ)
    (hb : 2^H≤b) : Prop :=
  ∀ (j : Fin C.history.length) (i : Fin n),
    Enc (Packed.Image.codec e) s
      (word b (base+i.val*stride r q H+(j.val/(2^H))*q))
      ⟨j.val%(2^H),(Nat.mod_lt _ (Nat.two_pow_pos H)).trans_le hb⟩ (C.right j i)

omit [Field F] in
theorem empty (B : C.history.length=0) : Image e C s d H hb :=
  fun a => Fin.elim0 (Fin.cast B a)

def changeBit (x y : Word b) (src dst : ℕ) : Word b :=
  let z := Bin.eval .bxor (Bin.eval .shr x (word b dst)) (Bin.eval .shr y (word b src))
  Bin.eval .bxor x (Bin.eval .shl (Bin.eval .band z (word b 1)) (word b dst))

theorem changeBit_at (x y : Word b) {i a c : ℕ} (hi : i<b) (ha : a<b) (hc : c<b) :
    bit (changeBit x y a c) i = if i=c then bit y a else bit x i := by
  unfold changeBit
  rw [bxor_bit _ _ hi,shl_bit _ hc hi]
  by_cases e : i=c
  · subst i
    simp only [Nat.le_refl,decide_true,Bool.true_and,Nat.sub_self,ite_true]
    have h : 0<b := Nat.zero_lt_of_lt ha
    rw [band_bit _ _ h,bxor_bit _ _ h,shr_bit _ hc h,shr_bit _ ha h,bit_word h]
    simp only [Nat.zero_add,Nat.testBit_zero, Nat.reduceMod]
    cases bit x c <;> cases bit y a <;> decide
  · rw [ite_eq_right e]
    by_cases hle : c ≤ i
    · have h : i-c<b := (Nat.sub_le _ _).trans_lt hi
      rw [band_bit _ _ h,bit_word h]
      have ne : i-c≠0 := by omega
      cases eq : i-c with
      | zero => exact False.elim (ne eq)
      | succ h => simp [Nat.testBit_succ,hle]
    · simp [hle]

def atom (j : ℕ) : List Op :=
  [.lit 110 j,.alu .add 111 108 110,.alu .add 112 109 110,
    .load 113 111,.load 114 112,.alu .shr 115 113 116,.alu .shr 117 114 118,
    .alu .bxor 117 117 115,.alu .band 117 117 119,.alu .shl 117 117 118,
    .alu .bxor 114 114 117,.store 112 114]

structure Args (s : State b) (p d src dst : ℕ) : Prop where
  inWord : s.reg 108=word b p
  outWord : s.reg 109=word b d
  inBit : s.reg 116=word b src
  outBit : s.reg 118=word b dst
  one : s.reg 119=word b 1

theorem atom_exec (A : Args s p d srcBit dstBit) (j : ℕ) :
    let t := execute (atom j) s
    Exec (block (atom j)) s 12 t ∧
      t.mem=(s.write (word b (d+j)) (changeBit
        (s.mem (word b (d+j))) (s.mem (word b (p+j))) srcBit dstBit)).mem := by
  intro t
  refine ⟨block_exec _ _,?_⟩
  change (s.write (Bin.eval .add (s.reg 109) (word b j)) (Bin.eval .bxor
    (s.mem (Bin.eval .add (s.reg 109) (word b j)))
    (Bin.eval .shl (Bin.eval .band (Bin.eval .bxor
      (Bin.eval .shr (s.mem (Bin.eval .add (s.reg 109) (word b j))) (s.reg 118))
      (Bin.eval .shr (s.mem (Bin.eval .add (s.reg 108) (word b j))) (s.reg 116)))
      (s.reg 119)) (s.reg 118)))).mem=_
  rw [A.inWord,A.outWord,A.inBit,A.outBit,A.one,wAdd,wAdd]
  rfl

theorem atom_saves (j : ℕ) (z : Reg)
    (h : z.val<110 ∨ z=116 ∨ 118≤z.val) :
    Rows.saves z (block (atom j))=true := by
  have ne (a : Reg) (ha : 110≤a.val ∧ a.val<118 ∧ a≠116) : z≠a := by
    intro eq;subst z
    rcases h with h|h|h
    · omega
    · exact ha.2.2 h
    · omega
  simp [atom,block,Rows.saves,Rows.silent,ne 110 (by decide),ne 111 (by decide),
    ne 112 (by decide),ne 113 (by decide),ne 114 (by decide),ne 115 (by decide),ne 117 (by decide)]

def planeCode : ℕ → ℕ → Cmd
  | _, 0 => .skip
  | j,k+1 => .seq (block (atom j)) (planeCode (j+1) k)

theorem plane_saves (j q : ℕ) (z : Reg)
    (h : z.val<110 ∨ z=116 ∨ 118≤z.val) : Rows.saves z (planeCode j q)=true := by
  induction q generalizing j with
  | zero => rfl
  | succ q ih => simp [planeCode,Rows.saves,atom_saves _ _ h,ih]

def RowEffect (s t : State b) (p d src dst begin q : ℕ) :=
  ∀ j, begin≤j → j<begin+q →
    t.mem (word b (d+j))=changeBit (s.mem (word b (d+j))) (s.mem (word b (p+j))) src dst

theorem planes (A : Args s p d srcBit dstBit)
    (pFit : p+j+q≤2^b) (dFit : d+j+q≤2^b)
    (apart : p+j+q≤d+j ∨ d+j+q≤p+j) :
    ∃ t, Exec (planeCode j q) s (12*q) t ∧
      RowEffect s t p d srcBit dstBit j q ∧ Gather.Outside s t (d+j) q := by
  induction q generalizing j s with
  | zero =>
    exact ⟨s,.skip,fun i h₀ h₁ => False.elim (by omega),fun _ _ => rfl⟩
  | succ q ih =>
    let v := execute (atom j) s
    obtain ⟨go,vm⟩ := atom_exec A j
    have keep (z : Reg) (hz : z.val<110 ∨ z=116 ∨ 118≤z.val) : v.reg z=s.reg z :=
      Rows.saved go z (atom_saves _ _ hz)
    have AV : Args v p d srcBit dstBit :=
      ⟨(keep _ (by decide)).trans A.inWord,(keep _ (by decide)).trans A.outWord,
        (keep _ (by decide)).trans A.inBit,(keep _ (by decide)).trans A.outBit,
        (keep _ (by decide)).trans A.one⟩
    obtain ⟨t,run,ef,fr⟩ := ih (j:=j+1) AV (by omega) (by omega) (by omega)
    have wordV := word_exact (b:=b) (show d+j<2^b by omega)
    have vKeep (a : Word b) (ha : a.val≠d+j) : v.mem a=s.mem a := by
      rw [vm]
      exact State.write_ne _ _ (by intro eq; rw [eq,wordV] at ha; exact ha rfl)
    refine ⟨t,?_,?_,?_⟩
    · rw [show 12*(q+1)=12+12*q by omega]
      exact .seq go run
    · intro i h₀ h₁
      by_cases eq : i=j
      · subst i
        rw [fr _ (Or.inl (by rw [wordV];omega)),vm,State.write_eq]
      · rw [ef i (by omega) (by omega)]
        have wi := word_exact (b:=b) (show d+i<2^b by omega)
        have wp := word_exact (b:=b) (show p+i<2^b by omega)
        rw [vKeep _ (by rw [wi];omega),vKeep _ (by rw [wp];omega)]
    · intro a ha
      exact (fr a (by omega)).trans (vKeep a (by omega))

end WMI.PivotCache.ReverseV
