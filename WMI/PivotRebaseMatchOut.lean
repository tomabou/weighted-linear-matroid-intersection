import WMI.PivotRebaseExport

/-!
# The algebraic meaning of the final slot maps

The left basic labels determine the common matching. On the right,
the output basis uses its own row order, not the order of the left
basis. One inverse-slot comparison per permanent ground label suffices
to obtain the exact flags needed by Double.
-/
namespace WMI.PivotCache.Rebase.Export
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.GX WMI.GX.Net.Priority
variable {F : Type} [Field F] {b q r n g h d i k y : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d i}

structure Maps (B : Book F r n) (m : Match a d i) : Prop where
  lhs : ∀ i, (B.layout false).basic i = Seed.index r n (.inl (m.b i))
  rhs : ∀ i, (B.layout true).basic i = Seed.index r n (.inl (m.b (m.π i)))

private theorem basic_mpr {w z : Fin n ⊕ Fin r → ℤ} (h : w = z)
    (u : GX.Perfect (GX.pad a.left) (GX.pad a.right) z) :
    ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr u).b=u.b ∧
    ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr u).π=u.π := by
  cases h
  exact ⟨rfl,rfl⟩

theorem maps {m : Match a d (i+1)} {out : Solver.Phase m} (full : out.state.deficit=0)
    (A : Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B out) :
    Maps B (Solver.close m out full) := by
  have aux : (Solver.close m out full).b=out.state.extract full ∧
      (Solver.close m out full).π=out.state.ρ.symm :=
    basic_mpr (a:=a) (round_goal m).symm (out.q.hp.finish full)
  constructor
  · intro j
    rw [A.left.basic,out.q.grid.left,Boundary.left_extract full,aux.1]
  · intro j
    rw [A.right.basic,out.q.grid.right,Boundary.right_extract full,aux.1,aux.2]
    rfl

noncomputable def flag (m : Match a d i) (x : Fin n ⊕ Fin r) : Bool := by
  classical
  exact decide (∃ j, m.b j=x)

noncomputable def place (B : Book F r n) (x : Fin n ⊕ Fin r) :=
  (B.layout false).labels.symm (Seed.index r n (.inl x))

theorem Maps.mem (A : Maps B m) (x : Fin n ⊕ Fin r) :
    Labels.slot (place B x) < r ↔ ∃ j, m.b j=x := by
  constructor
  · intro h
    have eq : (B.layout false).labels (place B x) = Seed.index r n (.inl x) :=
      Equiv.apply_symm_apply _ _
    generalize place B x=z at eq h
    cases z with
    | inl j =>
      change (B.layout false).basic j = _ at eq
      rw [A.lhs] at eq
      exact ⟨j,Sum.inl.inj ((Seed.index r n).injective eq)⟩
    | inr j => change r+j.val<r at h;omega
  · rintro ⟨j,rfl⟩
    unfold place
    rw [← A.lhs,GX.Layout.basic,Equiv.symm_apply_apply]
    exact j.isLt

theorem Maps.bit (A : Maps B m) (V : Present e B s hb g h) (x : Fin n ⊕ Fin r)
    (fit : SlotsInit.stop r n < 2^b) :
    transform true r (s.mem (word b (source r n false true+Prepare.idx x))) =
      word b (flag m x).toNat := by
  have inv := (V.image false).inv (place B x)
  unfold place at inv
  rw [Equiv.apply_symm_apply] at inv
  change s.mem (word b (source r n false true+Prepare.idx x)) = word b (Labels.slot (place B x)) at inv
  have h₁ := Labels.slot_lt (place B x)
  have h₂ : r+(n+r)<2^b := by unfold SlotsInit.stop Seed.cols at fit;omega
  rw [inv,transform,ite_eq_left rfl,Bin.eval,word_exact (h₁.trans h₂),word_exact (by omega)]
  classical
  by_cases h : ∃ j, m.b j=x
  · simp [A.mem x,flag,h]
  · simp [A.mem x,flag,h]

theorem Maps.basic (A : Maps B m) (V : Present e B s hb g h) (j : Fin r) (x : Bool) :
    transform false r (s.mem (word b (source r n x false+j.val))) =
      word b (Prepare.idx (m.b (if x then m.π j else j))) := by
  have eq := (V.image x).fwd (.inl j)
  change s.mem (word b (source r n x false+j.val)) = word b ((B.layout x).basic j).val at eq
  rw [eq]
  cases x
  · rw [A.lhs];rfl
  · rw [A.rhs];rfl

def protectedWord (r n j : ℕ) :=
  j < (First.layout r n).flag ∨ ((First.layout r n).key ≤ j ∧ j < Slots.base r n + 8*r)
    ∨ Slots.base r n + 10*r ≤ j

theorem protect {x c : Bool}
    (V : Present e B s hb g h)
    (W : Written s t c r (source r n x c) (dest r n x c) (count r n c) (count r n c)) :
    Present e B t hb g h ∧
      ∀ z : Word b, protectedWord r n z.val → t.mem z=s.mem z := by
  have keep (z : Word b) (hz : protectedWord r n z.val) : t.mem z=s.mem z := by
    apply W.frame z
    simp only [protectedWord,dest,count,First.layout,Slots.base] at hz ⊢
    split_ifs <;> omega
  have lo : 1 < (First.layout r n).flag := by
    simp only [First.layout,Cold.scratch,Cold.right,Cold.left];omega
  have hi : Slots.base r n + 10*r ≤ limit r n := by unfold limit second Seed.first;omega
  have f : 1 < 2^b := by
    have k := (V.image false).bound.hi
    have l := (SlotsInit.bounds false r n).1
    have := V.space.header
    unfold SlotsInit.inv at k;omega
  refine ⟨V.frame ⟨keep _ (Or.inl (by rw [word_exact (by omega)];omega)),
    keep _ (Or.inl (by rw [word_exact f];omega))⟩
    (fun a ha _ => keep a (Or.inr (Or.inr (hi.trans ha)))) ?_,keep⟩
  intro side j hj _
  exact keep j (Or.inr (Or.inr (hi.trans ((Nat.le_add_right _ _).trans
    ((V.space.low side).trans hj)))))

def program := Cmd.seq (run false true) (.seq (run false false) (run true false))
def ticks (r n : ℕ) := 180+8*n+24*r

structure Result (s : State b) (m : Match a d i) : Prop where
  bits : ∀ j, s.mem (word b ((First.layout r n).flag+Prepare.idx j))=word b (flag m j).toNat
  left : ∀ j : Fin r, Transfer.pl s r n j.val = Prepare.idx (m.b j)
  right : ∀ j : Fin r, Transfer.pr s r n j.val = Prepare.idx (m.b (m.π j))

theorem output (H : Present e B s hb g h) (A : Maps B m) (fit : SlotsInit.stop r n < 2^b) :
    ∃ t, Exec program s (ticks r n) t ∧ Result t m ∧ Present e B t hb g h ∧
      ∀ z : Word b, protectedWord r n z.val → t.mem z=s.mem z := by
  obtain ⟨v,hv,V⟩ := sweep (s:=s) ⟨H.rows,H.cols⟩ false true fit
  obtain ⟨U,fr⟩ := protect H V
  obtain ⟨w,hw,W⟩ := sweep (s:=v) ⟨U.rows,U.cols⟩ false false fit
  obtain ⟨Y,fw⟩ := protect U W
  obtain ⟨t,ht,T⟩ := sweep (s:=w) ⟨Y.rows,Y.cols⟩ true false fit
  obtain ⟨Z,ft⟩ := protect Y T
  have hi : Slots.base r n+10*r<2^b := by
    unfold SlotsInit.stop limit second Seed.first at fit;omega
  have hr := H.space.pos
  have hd : n+r<2^b := by unfold SlotsInit.stop Seed.cols at fit;omega
  refine ⟨t,?_,⟨?_,?_,?_⟩,Z,fun z hz => (ft z hz).trans ((fw z hz).trans (fr z hz))⟩
  · rw [show ticks r n = 59+(8*(n+r)+1)+(59+(8*r+1)+(59+(8*r+1))) by unfold ticks;omega]
    exact .seq hv (.seq hw ht)
  · intro j
    have hj := Link.label_lt j
    have lo : (First.layout r n).flag+Prepare.idx j < Slots.base r n := by
      simp only [First.layout,Slots.base];omega
    have addr := word_exact (b:=b) (lo.trans (lt_of_le_of_lt (Nat.le_add_right _ _) hi))
    rw [T.frame _ (Or.inl (by rw [addr];change _ < Slots.base r n+8*r+r;omega)),
      W.frame _ (Or.inl (by rw [addr];change _ < Slots.base r n+8*r;omega))]
    exact (V.past (Prepare.idx j) hj).trans (A.bit H j fit)
  · intro j
    have lo : Transfer.lpos r n j.val < Slots.base r n+8*r+r := Nat.add_lt_add_left j.isLt _
    have addr := word_exact (b:=b) (lo.trans (show Slots.base r n+8*r+r < 2^b by omega))
    unfold Transfer.pl
    rw [T.frame _ (Or.inl (by rw [addr];exact lo))]
    have eq : w.mem (word b (Transfer.lpos r n j.val)) = word b (Prepare.idx (m.b j)) :=
      (W.past _ j.isLt).trans (A.basic U j false)
    rw [eq,word_exact ((Link.label_lt _).trans hd)]
  · intro j
    have eq : t.mem (word b (Transfer.rpos r n j.val)) = word b (Prepare.idx (m.b (m.π j))) :=
      (T.past _ j.isLt).trans (A.basic Y j true)
    rw [Transfer.pr,eq,word_exact ((Link.label_lt _).trans hd)]

end WMI.PivotCache.Rebase.Export
