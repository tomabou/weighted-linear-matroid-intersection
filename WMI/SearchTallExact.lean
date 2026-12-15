import WMI.SearchTallFlip

/-!
# Chosen source lanes agree with the current reverse dictionary

Repeated sources are allowed. Every right crossing target is a single
basic slot in the current interval; neither the endpoints nor the IDs
are taken from the output. The last packet may be partial.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}
variable {T : Config} {inner : Cmd} {α time : ℝ} {N space : ℕ}
variable {quota : ℝ}
open WMI.PivotCache.CrossBlock
variable {off before valid base upL raw vt h fee L : ℕ} {W : Numeric.Warp} {M : Meta}
variable {origin : State b}

def slabU (C : Cache K r n) {first len : ℕ} (span : first+len≤r) :=
  Matrix.of (fun i : Fin len => C.left (⟨first+i.val,(Nat.add_lt_add_left i.isLt first).trans_le span⟩ : Fin r))

def slabV (C : Cache K r n) (R : Fin a → Fin n) :=
  Matrix.of (fun j => fun i : Fin a => C.right j (R i))

theorem exact_cell (C : Cache K r n) (R : Fin a → Fin n)
    (span : before*L+off+(p*L+valid)≤r) (i : Fin a) (j : Fin ((p+1)*L)) :
    let D := reverseD C R before off L p valid
    D.base i j + expand (fun z u => (slabU C span*slabV C R) z u) i j.val = D.eval i j := by
  dsimp only [reverseD]
  rw [pull_eval]
  change (shortEmbed (targetOrder r) before off (p*L+valid) L j).elim 0 ((transposed C).base (R i))
    + _=_
  unfold shortEmbed expand
  by_cases hj : j.val<p*L+valid
  · rw [ite_eq_left hj,dite_eq_left hj]
    have ht : before*L+off+j.val<r := by omega
    rw [targetOrder,dite_eq_left ht,Option.elim_some,Option.elim_some,transposed_eval,C.product]
    rfl
  · rw [ite_eq_right hj,dite_eq_right hj]
    exact zero_add _

theorem current_values (data : Numeric.Live enc C s (Nat.two_pow_pos H) hb raw)
    (cache : ReverseV.Image enc C s T.vt H hb)
    (chosen : IndexCopy.Index s T.line a ids) (map : ∀ i : Fin a, ids i.val=(R i).val)
    (uniform : IndexCopy.Index s T.table (max (max y C.history.length) (Rows.parts a (2^H))) id)
    (span : x+y≤r)
    (left : T.left=Mirror.head raw r+x*Start.leftStride q r)
    (ls : T.ls=Start.leftStride q r) (vs : T.vs=ReverseV.stride r q H) :
    Values enc T s H ids (slabU C span) (slabV C R) hb := by
  refine ⟨chosen,uniform,?_,?_⟩
  · intro i j lane hl
    rw [left,ls,Nat.add_assoc (Mirror.head raw r),← Nat.add_mul]
    exact data.factors.left ⟨x+i.val,by omega⟩ j lane hl
  · rw [vs]
    exact factor cache map

theorem parts (len : y=p*L+valid) (tail : 0<valid) (short : valid≤L) :
    Rows.parts y L=p+1 := by
  have l : 0<L := by omega
  have one : (valid+L-1)/L=1 := by
    apply Nat.div_eq_of_lt_le _ _ <;> omega
  unfold Rows.parts
  rw [len,show p*L+valid+L-1=L*p+(valid+L-1) by rw [Nat.mul_comm p L];omega,
    Nat.mul_add_div l,one]

theorem aligned {D : Cache K a ((p+1)*2^H)} {f : Fin a → ℕ → K}
    (image : Slice.Output enc s base off (2^H) a (p+1) f)
    (corr : Full enc s d H (fun j i => (A*Y) j i))
    (part : Rows.parts y (2^H)=p+1)
    (correct : ∀ i (j : Fin ((p+1)*2^H)), f i (off+j.val)+
        expand (fun z u => (A*Y) z u) i j.val = D.eval i j)
    (sum : ∀ i<a, ∀ j<p+1, ∀ (l : Fin b) (x y : K),
      Enc (Image.codec enc) s (word b (base+i*((p+1)*q)+j*q)) l x →
      Enc (Image.codec enc) s (word b (d+i*((p+1)*q)+j*q)) l y →
      Enc (Image.codec enc) t (word b (base+i*((p+1)*q)+j*q)) l (x+y)) :
    ∀ (i : Fin a) (j : Fin (p+1)) (l : Fin b), ∀ hl : l.val<2^H,
      Enc (Image.codec enc) t (word b (base+i.val*((p+1)*q)+j.val*q)) l
        (D.eval i ⟨j.val*2^H+l.val,Address.digit_lt j.isLt hl⟩) := by
  intro i j l hl
  unfold Full at corr
  rw [part] at corr
  rw [←correct]
  have e := image i j l hl
  have v := corr i j l hl
  rw [Nat.add_assoc off] at e
  rw [Nat.zero_add] at v
  exact sum _ i.isLt _ j.isLt l _ _ e v

end WMI.Search.Gather.Tall
