import WMI.SearchLeafMateRoom

/-! Generic signed matcher pass, including the reduced branch. Keep the
same physical opcodes. The compact ground enumeration is merely the
mathematical meaning of its native retained-order weight and label arrays. -/
namespace WMI.Search.LeafCursor.MateTape.Generic
open WMI.RAM WMI.Contract WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link WMI.PivotCache WMI.PivotCache.Seed
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Book Engines Aligned)
variable {F E L R : Type} [Field F] [DecidableEq E] {b q r n H g h p : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {s : State b} {hb : 2^H≤b}
  {B : Book F r n} {Z : Layout r n}
  {D₀ D₁ : Matrix (Fin r) E F} {c : Scale D₀ D₁} {z : Stage c L R}
  {f : V E r → Bool} {σ : E ≃ Fin (n+r)} {σ₀ : L ≃ Fin (n+r)} {σ₁ : R ≃ Fin (n+r)}
  {τ : (E ⊕ Fin r) ≃ Fin (cols r n)}

/-- Real ground tags (including input-padded ground labels) and extra
singleton tags are two disjoint contiguous physical subarrays. -/
structure Tags (τ : (E ⊕ Fin r) ≃ Fin (cols r n)) (σ : E≃Fin (n+r)) : Prop where
  live (v : E) : (τ (.inl v)).val=(σ v).val
  extra (v : Fin r) : n+r≤(τ (.inr v)).val

def ground (σ : E≃Fin (n+r)) (j : ℕ) (h : j<n+r) := σ.symm ⟨j,h⟩
omit [DecidableEq E] in
theorem ground_idx (σ : E≃Fin (n+r)) (j : ℕ) (h : j<n+r) :
    (σ (ground σ j h)).val=j := by rw [ground,Equiv.apply_symm_apply]

def slotOf (B : Book F r n) (τ : (E ⊕ Fin r)≃Fin (cols r n)) (v : E) :=
  (B.layout false).labels.symm (τ (.inl v))

noncomputable def values (B : Book F r n) (τ : (E ⊕ Fin r)≃Fin (cols r n)) (σ : E≃Fin (n+r))
    (z : Stage c L R) (j : ℕ) : Value :=
  if hj : j<n+r then
    let v := ground σ j hj
    ⟨Labels.slot (slotOf B τ v),c.w v,⟨z.x (.inl v),0,false⟩,⟨-z.y (.inl v),0,false⟩⟩
  else ⟨0,0,⟨0,0,false⟩,⟨0,0,false⟩⟩

theorem slot_matched (O : Twin.Aligned τ σ₀ σ₁ B z) (v : E) :
    Labels.slot (slotOf B τ v)<r ↔ matched z.state v := by
  let l := slotOf B τ v
  have basic (i : Fin r) : (B.layout false).labels (.inl i)=τ (z.state.b₀ i) := by
    rw [←z.q.grid.left,←O.left.basic]
    rfl
  refine ⟨?_,?_⟩
  · intro cf
    have eq : (B.layout false).labels l=τ (.inl v) := (B.layout false).labels.apply_symm_apply _
    cases T : l with
    | inl j =>
      rw [T,basic] at eq
      exact ⟨j,τ.injective eq⟩
    | inr k =>
      change Labels.slot l<r at cf
      rw [T] at cf
      change r+k.val<r at cf
      omega
  · rintro ⟨j,h⟩
    have eq : l=.inl j := by unfold l slotOf;rw [←h,←basic,Equiv.symm_apply_apply]
    change Labels.slot l<r
    rw [eq]
    exact j.isLt

omit [DecidableEq E] in
theorem reading (A : Present P Z B s H hb)
    (Tags' : Tags τ σ) (O : Twin.Aligned τ σ₀ σ₁ B z) (ord : Edit.Aligned z.p z.q.labels)
    (K : Edit.Initial z s (keybase r n) f)
    (weight : ∀ v : E, s.mem (word b ((First.layout r n).wt+(σ v).val))=Signed.enc b (c.w v))
    (w0 : ∀ v : E, Signed.Fits b (c.w v)) (w1 : ∀ v : E, Signed.Fits b (c.w v-1))
    (gap : ∀ v : E, Signed.Fits b (z.x (.inl v)-(-z.y (.inl v)))) :
    Input s 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt
      (keybase r n) (n+r) (values B τ σ z) := by
  intro j _ h
  rw [Nat.zero_add] at h ⊢
  let v := ground σ j h
  have pid : (σ v).val=j := ground_idx σ j h
  have tid : (τ (.inl v)).val=j := (Tags'.live v).trans pid
  have key (u : V E r) := (K _ (Edit.old z f u)
    (by rw [List.getElem?_map,ord.exists_at z.q.hl u];rfl)).1
  have x := key (false,.inl v)
  have y := key (true,.inl v)
  rw [O.tags,tid] at x y
  change Signed.dec (s.mem (word b (keybase r n+4*(2*j+0))))=z.x (.inl v) at x
  change Signed.dec (s.mem (word b (keybase r n+4*(2*j+1))))=-z.y (.inl v) at y
  rw [show 4*(2*j+0)=8*j by omega] at x
  rw [show keybase r n+4*(2*j+1)=keybase r n+8*j+4 by omega] at y
  have wt := weight v
  rw [pid] at wt
  let l := slotOf B τ v
  have eq : (B.layout false).labels l=τ (.inl v) := (B.layout false).labels.apply_symm_apply _
  have la := (A.one false).labels.inv l
  rw [eq,tid] at la
  unfold values
  rw [dite_eq_left h]
  exact ⟨la,(congrArg Signed.dec wt).trans (Signed.exact_decode (w0 v)),x,y,
    (Labels.slot_lt l).trans ((Nat.le_add_right _ _).trans_lt (A.room.planes false).xyy),gap v,w1 v⟩

theorem bits (T : Tags τ σ) (O : Twin.Aligned τ σ₀ σ₁ B z)
    (X : Tape s 0 (cols r n) p r (n+r) (values B τ σ z)) :
    ∀ side v, s.mem (word b (p+2*z.p.tag v+side.toNat))=
      word b ((WMI.Search.Build.gate z side v).toNat) := by
  intro side v
  let j := (τ v).val
  have ht : z.p.tag v=j := O.tags v
  have jlt : j<cols r n := (τ v).isLt
  have D := X j jlt
  rw [Nat.zero_add] at D
  have ebit : (values B τ σ z j).bit r (decide (j<n+r)) side=WMI.Search.Build.gate z side v := by
    cases hv : v with
    | inr k =>
      have q : ¬j<n+r := Nat.not_lt.mpr (by unfold j; rw [hv]; exact T.extra k)
      simp [q,Value.bit,MateGate.gate,WMI.Search.Build.gate]
    | inl x =>
      have eqIdx : j=(σ x).val := by unfold j;rw [hv];exact T.live x
      have q : j<n+r := eqIdx ▸ (σ x).isLt
      have xeq : ground σ j q=x := by
        apply σ.injective
        rw [ground,Equiv.apply_symm_apply]
        exact Fin.ext eqIdx
      have hit := slot_matched O x
      have same : decide (Labels.slot (slotOf B τ x)<r)=decide (matched z.state x) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq] using hit
      simp only [Value.bit,WMI.Search.Build.gate,decide_eq_true q,values,dite_eq_left q,xeq,same]
  rw [ht]
  cases side
  · simpa only [Bool.toNat_false,Nat.add_zero,ebit] using D.1
  · simpa only [Bool.toNat_true,ebit] using D.2

theorem phase_exec [DecidableEq F] (A : Present P Z B s H hb)
    (tag : Tags τ σ) (O : Twin.Aligned τ σ₀ σ₁ B z) (ord : Edit.Aligned z.p z.q.labels)
    (K : Edit.Initial z s (keybase r n) f) (base : s.reg 234=word b p)
    (R : MateTape.Room b 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt (keybase r n) p r (n+r))
    (weight : ∀ v : E, s.mem (word b ((First.layout r n).wt+(σ v).val))=Signed.enc b (c.w v))
    (w0 : ∀ v : E, Signed.Fits b (c.w v)) (w1 : ∀ v : E, Signed.Fits b (c.w v-1))
    (gap : ∀ v : E, Signed.Fits b (z.x (.inl v)-(-z.y (.inl v)))) :
    ∃ t k, Exec native s k t ∧ k≤37+36*cols r n ∧
      (∀ (side : Bool) v, t.mem (word b (p+2*z.p.tag v+side.toNat))=
        word b ((z.q.graph.mate side (z.p.tag v)).toNat)) ∧
      Frame s t p (2*cols r n) ∧ (∀ j, MateTape.Protected j → t.reg j=s.reg j) := by
  obtain ⟨t,k,F,bill,X,M,W⟩ := run A.rows A.cols base (reading A tag O ord K weight w0 w1 gap) R
  exact ⟨t,k,F,bill,fun i v => by rw [WMI.Search.Build.gate_exact];exact bits tag O X i v,M,W⟩

end WMI.Search.LeafCursor.MateTape.Generic
