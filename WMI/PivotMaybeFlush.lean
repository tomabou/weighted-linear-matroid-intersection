import WMI.PivotCapacityProbe

/-! # Eager capacity policy on the actual Word-RAM
Every pivot can run this code unconditionally: it reads the true active
count from the saved context and calls the flush only at a full block.
The optional flush is counted from its actual executed branch.
-/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n L g N : ℕ}
  {s : State b} {e : F ≃ Fin q} {C : Cache F r n}
  {hL : 0<L} {hb : L≤b}

def maybeFlush (inner : Cmd) (g : ℕ) : Cmd :=
  .seq (fullProbe g) (.branch 230 (flush inner g) .skip)

def afterLimit (C : Cache F r n) : Cache F r n :=
  if C.history.length=Cost.blockSize r then C.flush else C

theorem afterLimit_length (hk : C.history.length≤Cost.blockSize r) :
    (afterLimit C).history.length<Cost.blockSize r := by
  unfold afterLimit
  split
  · have := C.flush_length
    unfold Cost.blockSize
    omega
  · omega

theorem afterLimit_eval : (afterLimit C).eval=C.eval := by
  unfold afterLimit
  split
  · exact C.flush_eval
  · rfl

theorem maybeFlush_exec {inner : Cmd} {grid cw lease : ℕ} {η D : ℝ}
    (keep : Keeps inner) (pass : FlushBoot.Pass e grid η inner cw lease D)
    (H : Suspended e C s hL hb g N) (head : Header s N)
    (hw : Contract.wordBits cw N ≤ b)
    (hr : 0<r) (hrn : r≤n) (hrN : r≤N+1) (hn : n≤(N+2)^grid)
    (hk : C.history.length≤Cost.blockSize r) (hl : L≤logUnit n)
    (hoff : top (raw g N) q r n L ≤ (N+2)^grid) (headLeft : 1<ptr g N) :
    ∃ t steps, Exec (maybeFlush inner g) s steps t ∧
      Suspended e (afterLimit C) t hL hb g N ∧ (afterLimit C).eval=C.eval ∧
      (afterLimit C).history.length<Cost.blockSize r ∧
      FlushFrame s t (ptr g N) (top (raw g N) q r n L+(N+2)^lease) ∧
      Header t N ∧ Controls s t ∧
      ((C.history.length<Cost.blockSize r ∧ steps=probeBill g r+1 ∧ t.mem=s.mem) ∨
        (C.history.length=Cost.blockSize r ∧
          ∃ k, steps=probeBill g r+(1+flushBill g k+1) ∧
            ((k+1:ℕ):ℝ) ≤ D*n*(r:ℝ)^(1+η)/L)) := by
  obtain ⟨v,he,hM,hFlag,hCtr⟩ := full_probe H head hr
  have init := H.frame (t:=v) (fun a _ _ => congrFun hM a)
  have headv : Header v N := by unfold Header at *; rw [hM]; exact head
  have h1 : 1<2^b := by have : b<2^b := Nat.lt_two_pow_self; omega
  by_cases hEq : C.history.length=Cost.blockSize r
  · have flag : v.reg 230≠word b 0 := by
      rw [hFlag,ite_eq_left hEq]
      exact wNonzero h1 (by decide)
    obtain ⟨t,k,hF,hb',hSus,hFr,hh,hC⟩ :=
      flush_exec keep pass init headv hw hr hrn hrN hn hk hl hoff headLeft
    exact ⟨t,_,.seq he (.yes flag hF),by simpa [afterLimit,hEq] using hSus,afterLimit_eval,
      afterLimit_length hk,fun a ha => (hFr a ha).trans (congrFun hM a),hh,
      fun x hx => (hC x hx).trans (hCtr x hx),Or.inr ⟨hEq,k,rfl,hb'⟩⟩
  · have flag : v.reg 230=word b 0 := by rw [hFlag,ite_eq_right hEq]
    exact ⟨v,_,.seq he (.no flag .skip),by simpa [afterLimit,hEq] using init,afterLimit_eval,
      afterLimit_length hk,fun a _ => congrFun hM a,headv,hCtr,
      Or.inl ⟨by omega,rfl,hM⟩⟩

theorem probe_small (g r : ℕ) : probeBill g r+2 ≤ (g+24)*(Nat.sqrt r+1) := by
  rw [probeBill_exact,Nat.mul_add,Nat.mul_one]
  have h := Nat.mul_le_mul_right (Nat.sqrt r) (show 6≤g+24 by omega)
  omega

end WMI.PivotCache.Bank

