import WMI.PivotRebaseMatchOut

/-!
# The actual report command at the end of one digit

The low scalar obligations concern weights and prices, not flags,
matching labels, dictionaries, or the new physical bases. The report
derives these from the two real banks, takes no advice, and restores
the numerical postcondition for reuse by the next digit.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.GX WMI.GX.Net.Priority
variable {F : Type} [Field F] {b q r n g h d i k y : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d i}

structure Scalar (s : State b) (m : Match a d i) : Prop where
  obj : ∀ j : Fin n ⊕ Fin r,
    (s.mem (word b ((First.layout r n).obj+Prepare.idx j))).val = encodeInt (Prepare.padded a d j)
  wt : ∀ j : Fin n ⊕ Fin r,
    s.mem (word b ((First.layout r n).wt+Prepare.idx j)) = Signed.enc b (Trace.goal a d i j)
  lp : ∀ j : Fin n ⊕ Fin r,
    s.mem (word b ((First.layout r n).key+8*Prepare.idx j)) = Signed.enc b (m.u j)
  rp : ∀ j : Fin n ⊕ Fin r,
    s.mem (word b ((First.layout r n).key+8*Prepare.idx j+4)) = Signed.enc b (-m.v j)

def Room (b : ℕ) : (i : ℕ) → Match a d i → Prop
  | 0, _ => True
  | i+1, m => i<b ∧ (∀ j, Signed.Fits b (Trace.goal a d i j)) ∧
      (∀ j, Signed.Fits b (2*m.u j+1)) ∧ ∀ j, Signed.Fits b (2*(-m.v j)-1)

theorem ready (H : Present e B t hb g h) (fit : SlotsInit.stop r n < 2^b)
    (hb' : 1<b) (info : Scalar s m) (num : Room b i m)
    (M : Export.Result v m)
    (first : ∀ z : Word b, Export.protectedWord r n z.val → v.mem z=s.mem z)
    (second : Lower v t r n) : Outer.Posted (t.put 190 (word b i)) i m := by
  have hr := H.space.pos
  have hn := H.space.rank
  have hf : limit r n < 2^b := (Nat.le_add_right _ _).trans_lt fit
  have space := (Seed.space hr hf).1
  have hi : Slots.base r n + 10*r ≤ limit r n := by unfold limit Seed.second Seed.first;omega
  have slice (j : ℕ) (hj : j<Slots.base r n+10*r) : t.mem (word b j)=v.mem (word b j) :=
    second _ (by rw [word_exact (hj.trans space)];omega)
  have copied (j : ℕ) (hj : j<Slots.base r n+10*r) (h : Export.protectedWord r n j) :
      t.mem (word b j)=s.mem (word b j) :=
    (slice _ hj).trans (first _ (by rw [word_exact (hj.trans space)];exact h))
  have l (j : Fin r) : Transfer.pl t r n j.val = Prepare.idx (m.b j) := by
    unfold Transfer.pl
    rw [slice _ (by unfold Transfer.lpos;omega)]
    exact M.left j
  cases i with
  | zero => exact ⟨H.rows,H.cols,space,l⟩
  | succ i =>
    obtain ⟨bit,wt,left,right⟩ := num
    have hi' : i+1 < 2^b := by have := Nat.lt_two_pow_self (n:=b);omega
    have hx := WMI.Cost.Counter.step (s:=t.put 190 (word b (i+1))) (i:=i)
      (by rw [State.put_eq,word_exact hi'])
    change Link.Resident _ _
    refine ⟨H.rows,H.cols,hx.2.1,hb',bit,space,?_,?_,?_,?_,?_,l,?_,wt,left,right⟩
    · intro j
      have := Link.label_lt j
      change (t.mem _).val=_
      rw [copied _ (by simp only [First.layout,Slots.base];omega)
        (by simp only [Export.protectedWord,First.layout,Slots.base];omega)]
      exact info.obj j
    · intro j
      have := Link.label_lt j
      change t.mem _=_
      rw [copied _ (by simp only [First.layout,Slots.base];omega)
        (by simp only [Export.protectedWord,First.layout,Slots.base];omega)]
      exact info.wt j
    · intro j
      have := Link.label_lt j
      change t.mem _=_
      rw [slice _ (by simp only [First.layout,Slots.base];omega)]
      exact M.bits j
    · intro j
      have := Link.label_lt j
      change t.mem _=_
      rw [copied _ (by simp only [First.layout,Slots.base];omega)
        (by simp only [Export.protectedWord,First.layout,Slots.base];omega)]
      exact info.lp j
    · intro j
      have := Link.label_lt j
      change t.mem _=_
      rw [copied _ (by simp only [First.layout,Slots.base];omega)
        (by simp only [Export.protectedWord,First.layout,Slots.base];omega)]
      exact info.rp j
    · intro j
      change Transfer.pr t r n j.val=_
      unfold Transfer.pr
      rw [slice _ (by unfold Transfer.rpos;omega)]
      exact M.right j

def report (e : F ≃ Fin q) (g h : ℕ) := Cmd.seq Export.program (pair e g h)

theorem report_exec {m : Match a d (i+1)} {out : Solver.Phase m} (full : out.state.deficit=0)
    (H : Present e B s hb g h)
    (A : Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B out)
    (clean : B.Empty) (hq : q≤b) (hb' : 1<b) (fit : P.cell n < 2^b)
    (info : Scalar s (Solver.close m out full)) (num : Room b i (Solver.close m out full)) :
    ∃ t k, Exec (report e g h) s k t ∧ k ≤ (212+cost q g h)*(r*n) ∧
      Present e (book (Solver.close m out full)) t hb g h ∧
      t.mem (word b (P.cell n))=s.mem (word b (P.cell n)) ∧
      Outer.Posted (t.put 190 (word b i)) i (Solver.close m out full) := by
  have hs := P.arrays H.space
  have gap := (P.region 0 H.space).1
  have hw := hs.trans_lt (gap.trans_lt fit)
  obtain ⟨v,hv,M,V,fv⟩ := Export.output H (Export.maps full A) hw
  obtain ⟨t,k,ht,hk,T,ft⟩ := transition full V A clean hq hb' fit
  refine ⟨t,_,.seq hv ht,?_,T,?_,ready T hw hb' info num M fv (fun z hz => ft z (Or.inl hz))⟩
  · have hr := H.space.pos
    have hn := H.space.rank
    have hn' : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
    unfold Export.ticks
    rw [Nat.add_mul];omega
  · rw [ft _ (Or.inr (Or.inr (by rw [word_exact fit];exact gap)))]
    apply fv
    right;right;rw [word_exact fit]
    apply le_trans _ (hs.trans gap)
    unfold SlotsInit.stop limit Seed.second Seed.first
    omega

end WMI.PivotCache.Rebase
