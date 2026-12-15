import WMI.PivotSlotsInit

/-!
# Cold entry with two independent label maps and packed GX images

The physical cache and both directions of the slot permutation refer
to the same permanent column order. These are the input invariants for
a packed exchange; the pivot itself is not performed at initialization.
-/
namespace WMI.PivotCache.SlotsInit
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank

variable {F : Type} [Field F] {b q r n d g h : ℕ} {a : Problem F r n}
  {s t : State b} {e : F ≃ Fin q} {ha : a.admissible d} {hb : logUnit n ≤ b}

noncomputable def initialLayout (ha : a.admissible d) (side : Bool) :
    GX.Layout (Fin (cols r n)) (Fin (n+r)) F r :=
  ⟨order r (n+r),(Seed.initial ha side).base⟩

theorem initial_eval (ha : a.admissible d) (side : Bool) :
    (Seed.initial ha side).eval = (initialLayout ha side).A := by
  ext i j
  simp [Cache.eval,Seed.initial,initialLayout]

theorem initial_rep (ha : a.admissible d) (side : Bool) :
    (initialLayout ha side).Represents (initialLayout ha side).A := by
  let z := initialLayout ha side
  have key (i : Fin r) : z.basic i = Seed.index r n (.inr i) := copy i
  have eye : GX.cols z.A z.basic = 1 := by
    ext i j
    change z.A i (z.basic j) = _
    rw [key]
    change (if side then (Boot.first ha).initial.A₁ else
      (Boot.first ha).initial.A₀) i ((Seed.index r n).symm (Seed.index r n (.inr j))) = _
    rw [Equiv.symm_apply_apply]
    cases side <;> rfl
  exact ⟨by rw [eye, Matrix.det_one];exact one_ne_zero, by rw [eye,Matrix.one_mul], eye⟩

theorem free_column (ha : a.admissible d) (side : Bool) (x : Fin n ⊕ Fin r) :
    (initialLayout ha side).free (finSumFinEquiv x) = Seed.index r n (.inl x) := label x

def Open (e : F ≃ Fin q) (ha : a.admissible d) (s : State b) (hb : logUnit n ≤ b)
    (g h : ℕ) : Prop :=
  Dual e ha s hb g h ∧ ∀ side, Labels.Image s (index side r n) (inv side r n)
    (initialLayout ha side).labels

theorem preserve (D : Dual e ha s hb g h) (hg : 8 ≤ g) (hh : 8 ≤ h)
    (fit : stop r n < 2^b) (hq : q ≤ 2^b)
    (fr : ∀ x : Word b, x.val < limit r n ∨ stop r n ≤ x.val → t.mem x = s.mem x) :
    Dual e ha t hb g h := by
  have hf : limit r n < 2^b := by unfold stop at fit;omega
  have P : Pair e ha s s (r*cols r n) := by
    refine ⟨fun _ _ => rfl,D.boot.raw,?_⟩
    intro i j _
    rw [loc,← Nat.add_assoc (first r n),← Nat.add_assoc (second r n)]
    exact ⟨D.scalar false i j,D.scalar true i j⟩
  obtain ⟨T,U⟩ := Pair_frame P (fun x hx => fr x (Or.inl hx)) hf
  exact ⟨Boot.image ha T (Seed.space ha.1 hf).2.2.2 hq,
    D.left.frame (fun x hx _ => fr x (Or.inr ((stop_le ha.1 ha.2.1 hg).trans hx))),
    D.right.frame (fun x hx _ => fr x (Or.inr ((stop_le ha.1 ha.2.1 hh).trans hx))),U⟩

theorem keep (Y : Labels.Image s (index false r n) (inv false r n) (order r (n+r)))
    (fr : Load.Outside s t (index true r n) (2*cols r n)) :
    Labels.Image t (index false r n) (inv false r n) (order r (n+r)) := by
  have hf := Y.bound.hi
  have he : inv false r n + (r+(n+r)) = index true r n := by
    simp [inv,index,cols];omega
  have le : index false r n ≤ inv false r n := Nat.le_add_right _ _
  refine ⟨Y.bound,?_,?_⟩
  · intro x
    have := Labels.slot_lt x
    have hz : index false r n+Labels.slot x < index true r n := by omega
    rw [fr _ (Or.inl (by rw [word_exact (by omega)]; exact hz))]
    exact Y.fwd x
  · intro x
    have := (order r (n+r) x).isLt
    have hz : inv false r n+(order r (n+r) x).val < index true r n := by omega
    rw [fr _ (Or.inl (by rw [word_exact (by omega)]; exact hz))]
    exact Y.inv x

def both := Cmd.seq (init false) (init true)

theorem maps (D : Dual e ha s hb g h) (hg : 8 ≤ g) (hh : 8 ≤ h)
    (fit : stop r n < 2^b) (hq : q ≤ 2^b) :
    ∃ t k, Exec both s k t ∧ k ≤ 142*(r*n) ∧ Open e ha t hb g h := by
  have hr := ha.1
  have hn := ha.2.1
  obtain ⟨v,j,hv,hj,hf,A⟩ := initialized false D.boot.raw hr fit
  have D' := preserve D hg hh fit hq (t:=v) (by
    intro x hx;have := bounds false r n;exact hf x (by omega))
  obtain ⟨w,k,hw,hk,ht,B⟩ := initialized true D'.boot.raw hr fit
  have D'' := preserve D' hg hh fit hq (t:=w) (by
    intro x hx;have := bounds true r n;exact ht x (by omega))
  refine ⟨w,j+k,.seq hv hw,?_,D'',?_⟩
  · have hm : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
    unfold cols at hj hk
    omega
  · intro side
    cases side
    · exact keep A ht
    · exact B

def code (e : F ≃ Fin q) (d g h : ℕ) := Cmd.seq (dual e d g h) both

theorem compiled (enc : F ≃ Fin q) (d g lease : ℕ) (hg : 8 ≤ g) :
    let h := Bank.next q g lease
    let p := compile (code enc d g h)
    ∃ cw : ℕ, 0 < cw ∧ ∀ {r n b : ℕ} {a : Problem F r n} (ha : a.admissible d),
      wordBits cw n ≤ b →
      legalCode b p ∧ (inputWords enc a).length < 2^b ∧
      (∀ v ∈ inputWords enc a, v < 2^b) ∧
      stop r n ≤ ptr g n ∧
      top (raw g n) q r (cols r n) (logUnit n) + (n+2)^lease ≤ ptr h n ∧
      ∃ (hb : logUnit n ≤ b) (t : State b) (k : ℕ),
        Exec (code enc d g h) (Contract.initial (inputWords enc a)) k t ∧
        RAM.run p (k+1) (word b 0) (Contract.initial (inputWords enc a)) = some t ∧
        k+1 ≤ (dualBill q d g h+142)*(r*n) ∧ Open enc ha t hb g h := by
  intro h p
  obtain ⟨cw,hc,H⟩ := Bank.from_input enc d g lease hg
  let f := Cold.factor p q d 8
  refine ⟨cw+f,by omega,?_⟩
  intro r n b a ha hw
  have up : wordBits cw n ≤ b := (Nat.mul_le_mul_right _ (Nat.le_add_right cw f)).trans hw
  have up' : wordBits f n ≤ b := (Nat.mul_le_mul_right _ (Nat.le_add_left f cw)).trans hw
  obtain ⟨_,len,values,gap,hb,v,k,hv,_,hk,V⟩ := H ha up
  obtain ⟨legal,_,hs,_,hq⟩ := Cold.uniform enc a p d 8 ha.2.1 ha.2.2.1
  have hlegal := DriveWidth.legal_up up' legal
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) up'
  have sp := stop_le ha.1 ha.2.1 hg
  have fit := (stop_le ha.1 ha.2.1 (le_refl 8)).trans_lt
    ((Nat.le_add_left _ _).trans_lt (hs.trans_le cap))
  have hh : 8 ≤ h := by unfold h Bank.next;omega
  obtain ⟨t,j,hj,hj',T⟩ := maps V hg hh fit (hq.le.trans cap)
  have span : (code enc d g h).span < 2^b := by
    have hm := hlegal.1
    unfold p at hm
    rw [compile_length] at hm
    exact Nat.lt_of_succ_lt hm
  have run : Exec (code enc d g h) (Contract.initial (inputWords enc a)) (k+j) t :=
    .seq hv hj
  exact ⟨hlegal,len,values,sp,gap,hb,t,k+j,run,run.run_compile span,
    by rw [Nat.add_mul];unfold h;omega,T⟩

/-- Set the three slot array arguments from the physical header;
the two requested slot indices survive. -/
theorem Open.select {i : Fin r} {j : Fin (n+r)}
    (H : Open e ha s hb g h) (side : Bool)
    (hi : s.reg 103 = word b i.val) (hj : s.reg 104 = word b j.val) :
    let t := execute (SlotsInit.select side) s
    Exec (block (SlotsInit.select side)) s 31 t ∧ t.mem = s.mem ∧
      Labels.Args t (index side r n) (inv side r n) i j := by
  have fit : limit r n < 2^b := by
    have hs := (H.2 false).bound.hi
    have h₀ : 0 < cols r n := by have := ha.1; unfold cols;omega
    change index false r n + cols r n + cols r n ≤ _ at hs
    have hx := (bounds false r n).1
    omega
  obtain ⟨f,g,r,_,_,hm⟩ := addresses side H.1.boot.raw ha.1 fit
  exact ⟨block_exec _ _,hm,f,g,r,hi,hj⟩

end WMI.PivotCache.SlotsInit
