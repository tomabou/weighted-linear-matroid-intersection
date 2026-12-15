import WMI.PackedTail
import WMI.TensorTable

/-! Canonical field zeros in the final incomplete packet of every tensor row. -/
namespace WMI.TensorPrune.TailRows

open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Semiring F] {b q : ℕ}

def bump : List Op := [.alu .add 239 239 252,.alu .sub 251 251 253]
def scan (enc : F ≃ Fin q) : Cmd := .loop 251 (.seq (Tail.code enc) (block bump))
def ticks (q rows : ℕ) := 1+(13+6*q)*rows

structure Args (s : State b) (p valid L stride rows : ℕ) : Prop where
  tail : Tail.Input s p valid L
  count : s.reg 251 = word b rows
  step : s.reg 252 = word b stride
  one : s.reg 253 = word b 1

def Frame (s t : State b) (p rows stride size : ℕ) : Prop :=
  ∀ z : Word b, (∀ i<rows, z.val<p+i*stride ∨ p+i*stride+size≤z.val) → t.mem z = s.mem z

omit [Semiring F] in
private theorem maintain (enc : F ≃ Fin q) {s t : State b} {p : ℕ}
    (hf : p+q≤2^b)
    (h : ∀ z : Word b, p≤z.val → z.val<p+q → t.mem z=s.mem z)
    (lane : Fin b) (x : F) :
    Enc (Image.codec enc) t (word b p) lane x ↔ Enc (Image.codec enc) s (word b p) lane x := by
  unfold Enc
  refine forall_congr' (fun a => ?_)
  unfold hit
  rw [show slot (Image.codec enc) (word b p) a = word b (p+(enc a).val) from wAdd _ _]
  rw [h _]
  · rw [word_exact (by have := (enc a).isLt; omega)]; omega
  · rw [word_exact (by have := (enc a).isLt; omega)]; have := (enc a).isLt; omega

theorem execute (enc : F ≃ Fin q) {s : State b} {p valid L stride rows : ℕ}
    (h : Args s p valid L stride rows)
    (hVL : valid≤L) (hL : L≤b) (hL₀ : 0<L) (hq : q≤stride)
    (hfit : p+rows*stride≤2^b) (hr : rows<2^b) :
    ∃ t, Exec (scan enc) s (ticks q rows) t ∧ Frame s t p rows stride q ∧
      Args t (p+rows*stride) valid L stride 0 ∧
      (∀ j<rows, ∀ (lane : Fin b), lane.val < valid → ∀ x : F,
        Enc (Image.codec enc) s (word b (p+j*stride)) lane x →
        Enc (Image.codec enc) t (word b (p+j*stride)) lane x) ∧
      ∀ j<rows, ∀ lane : Fin b, valid≤lane.val → lane.val<L →
        Enc (Image.codec enc) t (word b (p+j*stride)) lane 0 := by
  induction rows generalizing s p with
  | zero =>
    exact ⟨s,by simpa [scan,ticks] using (.stop h.count : Exec (.loop 251 _) s 1 s),
      fun _ _ => rfl,by simpa using h,
      (fun j hj => False.elim (Nat.not_lt_zero _ hj)),fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ r ih =>
    simp only [Nat.succ_mul] at hfit
    obtain ⟨u,hu,huf,hdata,hzero⟩ := Tail.exec enc h.tail hVL hL hL₀ (by omega)
    let v := RAM.execute bump u
    have keep (z : Reg) (hz : z.val<242 ∨ 250<z.val) : u.reg z = s.reg z :=
      Rows.saved hu z (Tail.saves enc z hz)
    have hv : Args v (p+stride) valid L stride r := by
      refine ⟨⟨?_,(keep _ (by decide)).trans h.tail.valid,(keep _ (by decide)).trans h.tail.lanes⟩,
        ?_,(keep _ (by decide)).trans h.step,(keep _ (by decide)).trans h.one⟩
      · change Bin.eval .add (u.reg 239) (u.reg 252) = _
        rw [keep _ (by decide),keep _ (by decide),h.tail.ptr,h.step,wAdd]
      · change Bin.eval .sub (u.reg 251) (u.reg 253) = _
        rw [keep _ (by decide),keep _ (by decide),h.count,h.one,wSub hr (by omega)]
        rfl
    obtain ⟨t,ht,htf,hfinal,hout,hzero'⟩ := ih hv (by omega) (by omega)
    have hex : Exec (scan enc) s (ticks q (r+1)) t := by
      rw [show ticks q (r+1) = 1+((9+6*q)+bump.length)+1+ticks q r by
        simp [ticks,bump,Nat.mul_succ]; omega]
      exact .more (h.count ▸ wNonzero hr (by omega)) (.seq hu (block_exec _ _)) ht
    refine ⟨t,hex,?_,?_,?_,?_⟩
    · intro z hz
      apply (htf _ ?_).trans (huf _ ?_)
      · intro j hj
        simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm stride] using hz (j+1) (by omega)
      · simpa using hz 0 (by omega)
    · simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm stride] using hfinal
    · intro j hj lane hl x hX
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero] at hX ⊢
        apply (maintain enc (by omega) _ lane x).mpr (hdata lane hl x hX)
        intro z hzo hzi
        exact htf _ (fun i _ => Or.inl (by omega))
      | succ i =>
        have hi : i<r := by omega
        have hmul := Nat.mul_le_mul_right stride (show i+1≤r by omega)
        rw [Nat.succ_mul] at hmul
        have hX' : Enc (Image.codec enc) s (word b (p+stride+i*stride)) lane x := by
          simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm stride] using hX
        have hv' : Enc (Image.codec enc) v (word b (p+stride+i*stride)) lane x :=
          (maintain enc (by omega) (fun z hz _ => huf _ (Or.inr (by omega))) lane x).mpr hX'
        simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm stride] using hout i hi lane hl x hv'
    · intro j hj lane h₀ h₁
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        apply (maintain enc (by omega) _ lane 0).mpr (hzero lane h₀ h₁)
        intro z hzo hzi
        exact htf _ (fun i _ => Or.inl (by omega))
      | succ i =>
        simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm stride] using hzero' i (by omega) lane h₀ h₁

end WMI.TensorPrune.TailRows
