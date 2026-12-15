import WMI.CostReducedBankView
import WMI.PivotMaterialize

/-! Both scalar paired dictionary banks, from the actual compact first
image. The native Seed program is unchanged. All positions are the same
physical tags used by endpoint and forward/inverse tables. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.Packed.Walk
open WMI.Cost.Wide WMI.PivotCache
noncomputable section
variable {F : Type} [Field F] {b q r n d i j : ℕ} {a : Problem F r n} {e : F ≃ Fin q}
variable {start s t : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def seedEquiv (lab : Fin keep.card ≃ Kept keep) :
    ((Kept keep ⊕ Fin r) ⊕ Fin r) ≃ Fin (Seed.cols r keep.card) :=
  (atomEquiv lab).trans (finCongr (by unfold Seed.cols;omega))

theorem seed_tag (lab : Fin keep.card ≃ Kept keep) (j : Fin (Seed.cols r keep.card)) :
    slot lab ((seedEquiv lab).symm j)=j.val :=
  congrArg Fin.val ((seedEquiv lab).apply_symm_apply j)

def scalarDictionary (ha : a.admissible d) (lab : Fin keep.card ≃ Kept keep) (side : Bool) :
    Matrix (Fin r) (Fin (Seed.cols r keep.card)) F :=
  Matrix.submatrix
    (if side then (firstScale a d keep ha).initial.A₁ else (firstScale a d keep ha).initial.A₀)
    id (seedEquiv lab).symm

structure ScalarPair (e : F ≃ Fin q) (ha : a.admissible d) (lab : Fin keep.card ≃ Kept keep)
    (start s : State b) (done : ℕ) : Prop where
  frame : ∀ z : Word b, z.val<Seed.first r keep.card ∨ Seed.limit r keep.card≤z.val → s.mem z=start.mem z
  left : ∀ (i : Fin r) (j : Fin (Seed.cols r keep.card)), Seed.loc i.val j.val r keep.card<done →
    s.mem (word b (Seed.first r keep.card+Seed.loc i.val j.val r keep.card)) =
      Word.enc e b (scalarDictionary ha lab false i j)
  right : ∀ (i : Fin r) (j : Fin (Seed.cols r keep.card)), Seed.loc i.val j.val r keep.card<done →
    s.mem (word b (Seed.second r keep.card+Seed.loc i.val j.val r keep.card)) =
      Word.enc e b (scalarDictionary ha lab true i j)

theorem view_same {k p : ℕ} {x : Fin r} {y : Seed.Label r k} (hP : p=Cold.left k ∨ p=Cold.right r k)
    (fit : Seed.limit r k<2^b)
    (frame : ∀ z : Word b, z.val<Seed.first r k → s.mem z=start.mem z) :
    Boot.view s e p x y=Boot.view start e p x y := by
  rcases y with (y|y)|y <;> try rfl
  have hy := cell_lt x y
  have H : p+cell x y < Seed.first r k := by
    rcases hP with E|E <;> rw [E] <;> unfold Seed.first Slots.base scratch Cold.right <;> omega
  have hM : p+cell x y<2^b := by unfold Seed.limit Seed.second at fit;omega
  simp only [Boot.view,frame _ (by rw [word_exact hM];exact H)]

theorem scalar_cell (ha : a.admissible d) (H : FirstImage start e a d lab (firstScale a d keep ha))
    (B : ScalarPair e ha lab start s (Seed.loc i j r keep.card)) (C : Seed.Cursor s i j r keep.card)
    (hi : i<r) (hj : j<Seed.cols r keep.card) (fit : Seed.limit r keep.card<2^b) (hq : q≤2^b) :
    ∃ t n, Exec (Seed.cell e) s n t ∧ n≤26 ∧ Seed.Cursor t i (j+1) r keep.card ∧
      ScalarPair e ha lab start t (Seed.loc i (j+1) r keep.card) := by
  let x : Fin r := ⟨i,hi⟩
  let y : Fin (Seed.cols r keep.card) := ⟨j,hj⟩
  let l := (seedEquiv (r:=r) lab).symm y
  have hk := (Seed.space ha.1 fit).1
  have h₀ : s.mem (word b 0)=word b r := by
    rw [B.frame _ (.inl (by rw [word_exact (by omega)];unfold Seed.first Slots.base scratch Cold.right Cold.left;omega))]
    exact H.raw.input.h₀
  have h₁ : s.mem (word b 1)=word b keep.card := by
    rw [B.frame _ (.inl (by rw [word_exact (by omega)];unfold Seed.first Slots.base scratch Cold.right Cold.left;omega))]
    exact H.raw.input.h₁
  have P : View.Look (execute View.start s) x (Sum.map (physical lab) id l) := by
    apply positioned h₀ h₁ hk C.row
    change s.reg 210=word b (slot lab l)
    rw [seed_tag]
    exact C.col
  obtain ⟨n,v,E,rate,mem,L,R⟩ := View.read e P hk hq
  have A : Exec (View.code e) s (10+n) v := .seq (block_exec _ _) E
  have V := C.read (e:=e) A
  have lm := view_same (e:=e) (x:=x) (y:=Sum.map (physical lab) id l)
    (.inl (show Cold.left keep.card=Cold.left keep.card from rfl)) fit (fun z h => B.frame z (.inl h))
  have rm := view_same (e:=e) (x:=x) (y:=Sum.map (physical lab) id l)
    (.inr (show Cold.right r keep.card=Cold.right r keep.card from rfl)) fit (fun z h => B.frame z (.inl h))
  have VW : v.mem=s.mem := mem
  have viewKeep (p : ℕ) (j : Seed.Label r keep.card) :
      Boot.view (execute View.start s) e p x j=Boot.view s e p x j := by
    rcases j with (j|j)|j <;> rfl
  have E₀ := L.trans ((viewKeep _ _).trans (lm.trans (H.matrix x l).1))
  have E₁ := R.trans ((viewKeep _ _).trans (rm.trans (H.matrix x l).2))
  have a₀ : Seed.loc i j r keep.card<r*Seed.cols r keep.card := by
    have h := Nat.mul_le_mul_right (Seed.cols r keep.card) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    unfold Seed.loc
    omega
  have a₁ : Seed.first r keep.card+Seed.loc i j r keep.card<Seed.second r keep.card := by
    unfold Seed.second;omega
  have a₂ : Seed.second r keep.card+Seed.loc i j r keep.card<Seed.limit r keep.card := by
    unfold Seed.limit;omega
  have aL : Seed.first r keep.card+Seed.loc i j r keep.card<2^b := by
    have sec : Seed.second r keep.card≤Seed.limit r keep.card := Nat.le_add_right _ _
    exact a₁.trans (sec.trans_lt fit)
  have aR := a₂.trans fit
  let u := execute Seed.tick v
  have M (z : Word b) (l : z.val≠Seed.first r keep.card+Seed.loc i j r keep.card)
      (r' : z.val≠Seed.second r keep.card+Seed.loc i j r keep.card) : u.mem z=s.mem z := by
    rw [Seed.store V,ite_eq_right,ite_eq_right,VW]
    · intro H;rw [H,word_exact aL] at l;contradiction
    · intro H;rw [H,word_exact aR] at r';contradiction
  refine ⟨u,_,.seq A (block_exec _ _),by change 10+n+6≤26;omega,
    V.next hj (Seed.space ha.1 fit).2.2.1,⟨?_,?_,?_⟩⟩
  · intro z hz
    have hlo : Seed.first r keep.card≤Seed.second r keep.card := Nat.le_add_right _ _
    exact (M z (by omega) (by omega)).trans (B.frame z hz)
  · intro x' y' h
    have le : Seed.loc x'.val y'.val r keep.card≤Seed.loc i j r keep.card := by unfold Seed.loc at *;omega
    rcases lt_or_eq_of_le le with h₀|h₁
    · have fit' : Seed.first r keep.card+Seed.loc x'.val y'.val r keep.card<2^b := by omega
      have hlo : Seed.first r keep.card≤Seed.second r keep.card := Nat.le_add_right _ _
      rw [M _ (by rw [word_exact fit'];omega) (by rw [word_exact fit'];omega)]
      exact B.left x' y' h₀
    · obtain ⟨ex,ey⟩ := Address.digit_inj y'.isLt hj h₁
      rw [show x'=x from Fin.ext ex,show y'=y from Fin.ext ey]
      have ne : word b (Seed.first r keep.card+Seed.loc i j r keep.card)≠
          word b (Seed.second r keep.card+Seed.loc i j r keep.card) := by
        intro K
        have vv := congrArg Fin.val K
        rw [word_exact aL,word_exact aR] at vv
        unfold Seed.second at *
        omega
      change u.mem (word b (Seed.first r keep.card+Seed.loc i j r keep.card))=_
      rw [Seed.store V,ite_eq_right ne,ite_eq_left rfl]
      have Q : scalarDictionary ha lab false x y = (firstScale a d keep ha).initial.A₀ x l := rfl
      rw [Q]
      exact Fin.ext (E₀.trans (word_exact ((e _).isLt.trans_le hq)).symm)
  · intro x' y' h
    have le : Seed.loc x'.val y'.val r keep.card≤Seed.loc i j r keep.card := by unfold Seed.loc at *;omega
    rcases lt_or_eq_of_le le with h₀|h₁
    · have al : Seed.loc x'.val y'.val r keep.card<r*Seed.cols r keep.card := h₀.trans a₀
      have fit' : Seed.second r keep.card+Seed.loc x'.val y'.val r keep.card<2^b := by omega
      have Eq : Seed.second r keep.card=Seed.first r keep.card+r*Seed.cols r keep.card := rfl
      rw [M _ (by rw [word_exact fit'];omega) (by rw [word_exact fit'];omega)]
      exact B.right x' y' h₀
    · obtain ⟨ex,ey⟩ := Address.digit_inj y'.isLt hj h₁
      rw [show x'=x from Fin.ext ex,show y'=y from Fin.ext ey]
      change u.mem (word b (Seed.second r keep.card+Seed.loc i j r keep.card))=_
      rw [Seed.store V,ite_eq_left rfl]
      have Q : scalarDictionary ha lab true x y = (firstScale a d keep ha).initial.A₁ x l := rfl
      rw [Q]
      exact Fin.ext (E₁.trans (word_exact ((e _).isLt.trans_le hq)).symm)


theorem scalar_line {rem : ℕ} (ha : a.admissible d)
    (H : FirstImage start e a d lab (firstScale a d keep ha))
    (B : ScalarPair e ha lab start s (Seed.loc i j r keep.card)) (C : Seed.Cursor s i j r keep.card)
    (hi : i<r) (hr : j+rem=Seed.cols r keep.card)
    (fit : Seed.limit r keep.card<2^b) (hq : q≤2^b) :
    ∃ t n, Exec (.loop 93 (Seed.cell e)) s n t ∧ n≤28*rem+1 ∧
      Seed.Cursor t i (Seed.cols r keep.card) r keep.card ∧
      ScalarPair e ha lab start t (Seed.loc i (Seed.cols r keep.card) r keep.card) := by
  induction rem generalizing j s with
  | zero =>
    have eq : j=Seed.cols r keep.card := by simpa using hr
    subst j
    exact ⟨s,1,.stop (by rw [C.todo,Nat.sub_self]),by omega,C,B⟩
  | succ rem ih =>
    have bits := (Seed.space ha.1 fit).2.2.1
    have nz : s.reg 93≠word b 0 := by rw [C.todo];exact wNonzero (by omega) (by omega)
    obtain ⟨v,a,E,hA,V,Q⟩ := scalar_cell ha H B C hi (by omega) fit hq
    obtain ⟨t,z,F,hZ,R,D⟩ := ih Q V (by omega)
    exact ⟨t,_,.more nz E F,by omega,R,D⟩

theorem scalar_grid {rem : ℕ} (ha : a.admissible d)
    (H : FirstImage start e a d lab (firstScale a d keep ha))
    (B : ScalarPair e ha lab start s (i*Seed.cols r keep.card)) (C : Seed.Cursor s i 0 r keep.card)
    (hr : i+rem=r) (fit : Seed.limit r keep.card<2^b) (hq : q≤2^b) :
    ∃ t n, Exec (.loop 92 (Seed.row e)) s n t ∧ n≤(28*Seed.cols r keep.card+7)*rem+1 ∧
      Seed.Cursor t r 0 r keep.card ∧ ScalarPair e ha lab start t (r*Seed.cols r keep.card) := by
  induction rem generalizing i s with
  | zero =>
    have eq : i=r := by simpa using hr
    subst i
    exact ⟨s,1,.stop (by rw [C.rows,Nat.sub_self]),by omega,C,B⟩
  | succ rem ih =>
    have bits := (Seed.space ha.1 fit).2.1
    have nz : s.reg 92≠word b 0 := by rw [C.rows];exact wNonzero (by omega) (by omega)
    obtain ⟨v,a,E,hA,V,Q⟩ := scalar_line (j:=0) ha H B C (by omega) (Nat.zero_add _) fit hq
    have next : ScalarPair e ha lab start (execute Seed.advance v) ((i+1)*Seed.cols r keep.card) := by
      rw [Nat.succ_mul]
      exact ⟨Q.frame,Q.left,Q.right⟩
    obtain ⟨t,z,F,hZ,R,D⟩ := ih next (V.down (by omega) bits) (by omega)
    refine ⟨t,_,.more nz (.seq E (block_exec _ _)) F,?_,R,D⟩
    change 1+(a+4)+1+z≤_
    rw [Nat.mul_succ]
    omega

theorem scalar_materialize (ha : a.admissible d)
    (H : FirstImage s e a d lab (firstScale a d keep ha))
    (fit : Seed.limit r keep.card<2^b) (hq : q≤2^b) :
    ∃ t n, Exec (Seed.code e) s n t ∧ n≤(28*Seed.cols r keep.card+7)*r+25 ∧
      ScalarPair e ha lab s t (r*Seed.cols r keep.card) := by
  have O := seed_cursor H.raw.input.h₀ H.raw.input.h₁
  have Z : ScalarPair e ha lab s (execute Seed.start s) (0*Seed.cols r keep.card) :=
    ⟨fun _ _ => rfl,fun _ _ h => False.elim (by omega),fun _ _ h => False.elim (by omega)⟩
  obtain ⟨t,n,E,N,_,B⟩ := scalar_grid ha H Z O (Nat.zero_add _) fit hq
  exact ⟨t,_,.seq (block_exec _ _) E,by change 24+n≤_;omega,B⟩

theorem ScalarPair.complete (ha : a.admissible d)
    (A : ScalarPair e ha lab start s (r*Seed.cols r keep.card)) (side : Bool)
    (i : Fin r) (j : Fin (Seed.cols r keep.card)) :
    s.mem (word b (Bank.src side r keep.card+i.val*Seed.cols r keep.card+j.val)) =
      Word.enc e b (scalarDictionary ha lab side i j) := by
  have h := Nat.mul_le_mul_right (Seed.cols r keep.card) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have loc : Seed.loc i.val j.val r keep.card<r*Seed.cols r keep.card := by
    have := j.isLt
    unfold Seed.loc;omega
  rw [Nat.add_assoc]
  cases side
  · exact A.left i j loc
  · exact A.right i j loc

end
end WMI.Cost.WideOuter.Reduced

