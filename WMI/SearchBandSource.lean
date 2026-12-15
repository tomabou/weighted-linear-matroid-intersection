import WMI.SearchBandProjection
import WMI.SearchStripeReady

/-!
# Recover all source serials from their live labels

Allocation on the right includes holes. These are read only under the
Caller guard, hence no artificially fabricated free-slot rows are needed.
-/
namespace WMI.Search.Build.Band
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather


open Stripe
variable {f : Fin w → (E ⊕ Fin r)}

noncomputable def sourceItems (A : Priority.Stage c F₀ F₁)
    (side : Bool) (f : Fin w → (E ⊕ Fin r)) (j : ℕ) : Stripe.Item :=
  if h : j<w then
    ⟨A.p.tag (f ⟨j,h⟩),false,token A side (f ⟨j,h⟩)⟩
  else ⟨0,false,0⟩

structure SourceImage (A : Priority.Stage c F₀ F₁) (side : Bool)
    (s : State b) (a q d : ℕ) (f : Fin w → (E ⊕ Fin r)) : Prop where
  tags : ∀ i, s.mem (word b (a+i.val))=word b (A.p.tag (f i))
  names : Serials A s side q
  low : a+w≤d
  mid : ∀ i, q+A.p.tag (f i)<d

omit [DecidableEq E] [DecidableEq K] in
theorem SourceImage.keep (src : SourceImage A side s a q d f)
    (fit : d≤2^b) (more : d≤e)
    (all : ∀ z, q+A.p.tag z<d)
    (fr : ∀ z : Word b, z.val<d → t.mem z=s.mem z) :
    SourceImage A side t a q e f := by
  have same (j : ℕ) (hj : j<d) := fr (word b j) (by rwa [word_exact (by omega)])
  have lo := src.low
  exact ⟨fun i => (same _ (by have := i.isLt;omega)).trans (src.tags i),
    fun z => (same _ (all z)).trans (src.names z),by omega,fun i => (src.mid i).trans_le more⟩

omit [DecidableEq E] [DecidableEq K] in
theorem SourceImage.tape (src : SourceImage A side s a q d f) :
    SourceRows.Tape s a q d (planes r) w (sourceItems A side f) := by
  intro i hi
  have lo := src.low
  rw [sourceItems,dite_eq_left hi]
  refine ⟨src.tags ⟨i,hi⟩,src.names _,by omega,src.mid _,?_⟩
  dsimp only [token]
  split <;> exact serial_small _ _

def Decodes (A : Priority.Stage c F₀ F₁) (side : Bool)
    (f : Fin w → (E ⊕ Fin r)) (rows : Node → ℕ) :=
  ∀ v, Caller A side v → ∀ z, v=.source side (A.p.tag z) →
    ∃ i, rows v=i.val ∧ f i=z

omit [DecidableEq E] [DecidableEq K] in
theorem left_decodes (Z : TwinDual.Layout r n) (aligned : Twin.Aligned π σ τ Bk A) :
    Decodes A false A.state.b₀ (Numeric.rows Bk Z false) := by
  intro v call z eq
  obtain ⟨i,id⟩ := call
  exact ⟨i,(Numeric.left_read aligned i id).2,A.p.inj (Node.source.inj (id.symm.trans eq)).2⟩

noncomputable def rightSource (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (Z : TwinDual.Layout r n) :=
  (Z.data true).perm.trans π.symm

omit [DecidableEq E] [DecidableEq K] in
theorem right_decodes (Z : TwinDual.Layout r n) (aligned : Twin.Aligned π σ τ Bk A) :
    Decodes A true (rightSource π Z) (Numeric.rows Bk Z true) := by
  intro v call z eq
  obtain ⟨e,id,_⟩ := call
  refine ⟨_,(Numeric.right_read (Z:=Z) aligned e id).2,?_⟩
  have lab : Sum.inl e=z := A.p.inj (Node.source.inj (id.symm.trans eq)).2
  simp only [rightSource,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply,lab]

omit [DecidableEq E] [DecidableEq K] in
theorem SourceImage.run {rows : Node → ℕ}
    (image : SourceImage A side s a q d f) (links : Decodes A side f rows)
    (pins : SourceRows.Pins s a q d (planes r) w)
    (small : planes r≤b) (big : 1<b) (fit : d+w*planes r<2^b) :
    ∃ t, Exec SourceRows.code s (w*(10*planes r+11)+1) t ∧
      Machine.Wrote d (d+w*planes r) s t ∧ Pool A side t d rows := by
  obtain ⟨t,go,fr,out⟩ := Stripe.broadcast (A:=A) (side:=side) (rows:=rows)
    pins image.tape small big (by have := image.low;omega) fit (by
      intro v hv z eq
      obtain ⟨i,hi,rfl⟩ := links v hv z eq
      rw [hi,sourceItems,dite_eq_left i.isLt]
      exact ⟨i.isLt,rfl⟩)
  refine ⟨t,go,⟨?_,fr⟩,out⟩
  intro i hi
  unfold Machine.keep at hi
  exact SourceRows.saved go i (by omega)

end WMI.Search.Build.Band
