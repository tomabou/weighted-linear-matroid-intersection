import WMI.TensorGaussChoose
import WMI.TensorGaussApply

/-! The same fixed loop computes the scalar left inverse and its native
clock. The only nonzero determinant premise is for the actual chosen
minor; every subsequent pivot is discovered in machine memory. -/
namespace WMI.TensorPrune.GaussControl
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Gauss (Good Square reorder)
open WMI.TensorPrune.GaussImage
variable {F : Type} [Field F] [DecidableEq F] {b q n : ℕ} {s : State b}

def bill (n : ℕ) := (34*n+71)*n+50

theorem step_exec (e : F ≃ Fin q) {base tmp mul sub inv i m : ℕ}
    {K A B : Square F n} (hi : i+(m+1)=n)
    (S : Args s base n i (m+1) tmp mul sub inv)
    (H : Holds e s base A B) (G : Good K A B i)
    (R : Room b q n base tmp mul sub inv)
    (hM : Table e (·*·) s mul) (hS : Table e (·-·) s sub)
    (hI : WMI.PivotCache.Append.Inverses e s inv) :
    ∃ (t : State b) (k : ℕ) (A' B' : Square F n), Exec (step e) s k t ∧ k≤bill n-2 ∧
      Holds e t base A' B' ∧ Good K A' B' (i+1) ∧ Args t base n (i+1) m tmp mul sub inv ∧
      Frame s t base (n*(2*n)) tmp (2*n) := by
  let p : Fin n := ⟨i,by omega⟩
  have rem : n-p.val=m+1 := by dsimp [p];omega
  have htmp := R.tmpGap
  have htf := R.tmpFit
  have hmf := R.mulGap
  have hsf := R.subGap
  have hif := R.invGap
  obtain ⟨u,k,j,hU,hk,hj,hn,hImage,h110,hst,hF⟩ := find_swap e p
    (by rwa [rem]) H G (by omega) R.width R.field.le R.one
  have Su := S.keep hst
  have hMu := ElimRAM.preserves_table e (·*·) (by omega : mul+q*q≤2^b)
    (.inr hmf : base+n*(2*n)≤mul ∨ mul+q*q≤base) hF hM
  have hSu := ElimRAM.preserves_table e (·-·) (by omega : sub+q*q≤2^b)
    (.inr hsf : base+n*(2*n)≤sub ∨ sub+q*q≤base) hF hS
  have hIu : WMI.PivotCache.Append.Inverses e u inv := by
    intro x
    have hq := (e x).isLt
    rw [hF _ (.inl (by rw [word_exact (by omega)]; omega))]
    exact hI x
  let X := reorder p j A
  let Y := reorder p j B
  obtain ⟨v,l,hV,hl,hRes,hst',hF'⟩ := apply_exec e p Su h110 hImage R hMu hSu hIu
  let t := execute bump v
  have Sv := Su.keep hst'
  have ht : Args t base n (i+1) m tmp mul sub inv := bumped Sv (by have := R.width;omega)
  have tm : t.mem=v.mem := rfl
  refine ⟨t,k+l+bump.length,Gauss.step X X p,Gauss.step X Y p,?_,?_,?_,G.advance hj hn,ht,?_⟩
  · change Exec (.seq (scanPart e) (.seq swapPart (.seq (normPart q) (.seq (sweepPart q) (block bump))))) s _ t
    cases hU with
    | seq u₁ u₂ =>
      cases hV with
      | seq v₁ v₂ => simpa only [Nat.add_assoc] using Exec.seq u₁ (.seq u₂ (.seq v₁ (.seq v₂ (block_exec _ _))))
  · have : bump.length=2 := rfl
    unfold bill
    rw [Nat.add_mul] at hl ⊢
    omega
  · intro a c
    rw [tm]
    exact hRes a c
  · intro a ha hb
    exact (congrFun tm a).trans ((hF' a ha hb).trans (hF a ha))

theorem invert_loop (e : F ≃ Fin q) {base tmp mul sub inv i m : ℕ}
    {K A B : Square F n} (hi : i+m=n) (S : Args s base n i m tmp mul sub inv)
    (H : Holds e s base A B) (G : Good K A B i)
    (R : Room b q n base tmp mul sub inv)
    (hM : Table e (·*·) s mul) (hS : Table e (·-·) s sub)
    (hI : WMI.PivotCache.Append.Inverses e s inv) :
    ∃ (t : State b) (k : ℕ) (I : Square F n), Exec (loop e) s k t ∧ k≤bill n*m+1 ∧
      Holds e t base 1 I ∧ I*K=1 ∧ Frame s t base (n*(2*n)) tmp (2*n) := by
  induction m generalizing s A B i with
  | zero =>
    have hi' : i=n := by simpa using hi
    subst i
    have he : A=1 := Matrix.ext fun a c => G.cols a c c.isLt
    exact ⟨s,1,B,.stop S.left,by simp,he ▸ H,G.finish,fun _ _ _=>rfl⟩
  | succ m ih =>
    obtain ⟨u,k,A',B',hU,hk,hu,G',Sa,fr⟩ := step_exec e hi S H G R hM hS hI
    have htmp := R.tmpGap
    have htf := R.tmpFit
    have hmf := R.mulGap
    have hsf := R.subGap
    have hif := R.invGap
    have fLo : Row.Frame s u base (tmp+2*n-base) := by
      intro a ha
      exact fr a (by omega) (by omega)
    have hmU := ElimRAM.preserves_table e (·*·) (by omega : mul+q*q≤2^b)
      (.inr hmf : base+(tmp+2*n-base)≤mul ∨ mul+q*q≤base) fLo hM
    have hsU := ElimRAM.preserves_table e (·-·) (by omega : sub+q*q≤2^b)
      (.inr hsf : base+(tmp+2*n-base)≤sub ∨ sub+q*q≤base) fLo hS
    have hiU : WMI.PivotCache.Append.Inverses e u inv := by
      intro x
      have hq := (e x).isLt
      rw [fLo _ (.inl (by rw [word_exact (by omega)]; omega))]
      exact hI x
    obtain ⟨t,k',I,he,hk',hR,hInv,hfr⟩ := ih (by omega) Sa hu G' hmU hsU hiU
    have nz : s.reg 104 ≠ word b 0 := S.left ▸ wNonzero (by have := R.width; omega) (by omega)
    refine ⟨t,_,I,.more nz hU he,?_,hR,hInv,
      fun a h₀ h₁ => (hfr a h₀ h₁).trans (fr a h₀ h₁)⟩
    rw [Nat.mul_succ]
    have : 2≤bill n := by unfold bill;omega
    omega

def inversePrep : List Op :=
  [.mov 250 171,.mov 251 172,.mov 100 162,.mov 101 163,.alu .add 102 163 163,
    .lit 103 0,.mov 104 163,.alu .mul 105 163 102,.alu .add 105 100 105,
    .mov 106 174,.mov 107 175,.mov 108 188,.lit 109 1]
def inverseEnd : List Op :=
  [.mov 171 250,.mov 172 251,.mov 162 100,.mov 163 101,.mov 174 106,.mov 175 107,.mov 188 108]
def inverseCode (e : F ≃ Fin q) : Cmd :=
  .seq (block inversePrep) (.seq (loop e) (block inverseEnd))

omit [DecidableEq F] in
theorem loop_saves (e : F ≃ Fin q) {r : Reg}
    (hr : (100≤r.val ∧ r.val≤109 ∧ r≠103 ∧ r≠104) ∨ 219<r.val) :
    Rows.saves r (loop e)=true := by
  have hp : Pinned r := by unfold Pinned; omega
  have hn1 : r≠103 := by
    rcases hr with h|h
    · exact h.2.2.1
    · intro E
      rw [E] at h
      contradiction
  have hn2 : r≠104 := by
    rcases hr with h|h
    · exact h.2.2.2
    · intro E
      rw [E] at h
      contradiction
  simp [loop,step,bump,Rows.saves,Rows.silent,block,scanPart_saves e hp,swapPart_saves (.inl hp),
    normPart_saves q hp,sweepPart_saves q hp,hn1,hn2]

omit [DecidableEq F] in
theorem inverse_prep {base mul sub inv : ℕ}
    (hB : s.reg 162=word b base) (hN : s.reg 163=word b n)
    (hM : s.reg 174=word b mul) (hS : s.reg 175=word b sub)
    (hI : s.reg 188=word b inv) :
    Args (execute inversePrep s) base n 0 n (base+n*(2*n)) mul sub inv := by
  let u := execute inversePrep s
  have h102 : u.reg 102=word b (2*n) := by
    change Bin.eval .add (s.reg 163) (s.reg 163)=_
    rw [hN,wAdd,Nat.two_mul]
  have h105 : u.reg 105=word b (base+n*(2*n)) := by
    change Bin.eval .add (s.reg 162) (Bin.eval .mul (s.reg 163) (u.reg 102))=_
    rw [hB,hN,h102,wMul,wAdd]
  exact ⟨hB,hN,h102,rfl,hN,h105,hM,hS,hI,rfl⟩

theorem inverse_exec (e : F ≃ Fin q) {base mul sub inv : ℕ} {K : Square F n}
    (hB : s.reg 162=word b base) (hN : s.reg 163=word b n)
    (hM : s.reg 174=word b mul) (hS : s.reg 175=word b sub)
    (hI : s.reg 188=word b inv)
    (H : Holds e s base K 1) (hd : K.det≠0)
    (R : Room b q n base (base+n*(2*n)) mul sub inv)
    (M : Table e (·*·) s mul) (S : Table e (·-·) s sub)
    (I : WMI.PivotCache.Append.Inverses e s inv) :
    ∃ (t : State b) (k : ℕ) (J : Square F n),
      Exec (inverseCode e) s k t ∧ k≤bill n*n+21 ∧
      Holds e t base 1 J ∧ J*K=1 ∧ Row.Frame s t base (n*(2*n)+2*n) ∧
      t.reg 162=s.reg 162 ∧ t.reg 163=s.reg 163 ∧
      t.reg 171=s.reg 171 ∧ t.reg 172=s.reg 172 ∧
      t.reg 174=s.reg 174 ∧ t.reg 175=s.reg 175 ∧ t.reg 188=s.reg 188 ∧
      (∀ r : Reg, 220≤r.val → r.val≤237 → t.reg r=s.reg r) := by
  let u := execute inversePrep s
  have hu : u.mem=s.mem := rfl
  have hA := inverse_prep hB hN hM hS hI
  obtain ⟨v,k,J,hv,hk,hJ,hJK,hf⟩ := invert_loop e (Nat.zero_add n) hA
    (show Holds e u base K 1 from H) (Good.start K hd) R
    (by intro a c; rw [hu]; exact M a c) (by intro a c; rw [hu]; exact S a c)
    (by intro a; rw [hu]; exact I a)
  let t := execute inverseEnd v
  have keep (r : Reg) (hr : (100≤r.val ∧ r.val≤109 ∧ r≠103 ∧ r≠104) ∨ 219<r.val) :
      v.reg r=u.reg r := Rows.saved hv r (loop_saves e hr)
  have hm : t.mem=v.mem := rfl
  refine ⟨t,_,J,.seq (block_exec _ _) (.seq hv (block_exec _ _)),?_,?_,hJK,?_,
    keep 100 (by decide),keep 101 (by decide),keep 250 (by decide),keep 251 (by decide),
    keep 106 (by decide),keep 107 (by decide),keep 108 (by decide),?_⟩
  · have : inversePrep.length=13 := rfl
    have : inverseEnd.length=7 := rfl
    omega
  · intro i j
    rw [hm]
    exact hJ i j
  · intro a ha
    exact (congrFun hm a).trans (hf a (by omega) (by omega))
  · intro r r₁ r₂
    have ne (w : Reg) (hw : w.val<220 ∨ 237<w.val) : r≠w := by
      intro E
      rw [E] at r₁ r₂
      omega
    have hu' : u.reg r=s.reg r := by
      simp [u,inversePrep,Op.exec,State.put,ne 250 (by decide),ne 251 (by decide),
        ne 100 (by decide),ne 101 (by decide),ne 102 (by decide),ne 103 (by decide),
        ne 104 (by decide),ne 105 (by decide),ne 106 (by decide),ne 107 (by decide),
        ne 108 (by decide),ne 109 (by decide)]
    rw [show t.reg r=v.reg r by simp [t,inverseEnd,Op.exec,State.put,
      ne 171 (by decide),ne 172 (by decide),ne 162 (by decide),ne 163 (by decide),
      ne 174 (by decide),ne 175 (by decide),ne 188 (by decide)],keep r (.inr (by omega)),hu']

end WMI.TensorPrune.GaussControl
