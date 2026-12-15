import WMI.SearchBandTapes

/-!
# A backward cursor for live targets among arbitrary holes

After considering the suffix [k,w), best is its first active slot, or
w when every slot in the suffix is dead.  The first *unaccepted* active
slot proves that every earlier active target has rank at least the cut.
-/ 
namespace WMI.Search.Build.Band.Seek
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g m cut best here old upper : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather

def rank (X : Axis A side w) (i : Fin w) :=
  A.q.graph.rank (.target side (A.p.tag (X.label i)))

structure Suffix (X : Axis A side w) (cut k best : ℕ) : Prop where
  room : k≤w
  top : ∀ i : Fin w, k ≤ i.val → X.live i=true → rank X i<cut
  min : ∀ i : Fin w, k ≤ i.val → X.live i=true → best ≤ i.val
  src : best=w ∨ ∃ i : Fin w, k ≤ i.val ∧ X.live i=true ∧ best=i.val

theorem fresh (X : Axis A side w) (cut : ℕ) : Suffix X cut w w :=
  ⟨le_rfl,fun i hi => by have := i.isLt;omega,
    fun i hi => by have := i.isLt;omega,.inl rfl⟩

theorem Suffix.pass (inv : Suffix X cut k best) (mono : cut≤upper) :
    Suffix X upper k best :=
  ⟨inv.room,fun i hi live => (inv.top i hi live).trans_le mono,inv.min,inv.src⟩

theorem Suffix.dead (inv : Suffix X cut (k+1) best) (j : Fin w)
    (id : j.val=k) (retired : X.live j=false) :
    Suffix X cut k best := by
  have more (i : Fin w) (hi : k ≤ i.val) (live : X.live i=true) : k+1 ≤ i.val := by
    have ne : j.val≠i.val := by intro eq;rw [Fin.ext eq,live] at retired;contradiction
    omega
  refine ⟨by have := j.isLt;omega,fun i hi t => inv.top i (more i hi t) t,
    fun i hi t => inv.min i (more i hi t) t,?_⟩
  rcases inv.src with z|⟨i,hi,t,p⟩
  · exact .inl z
  · exact .inr ⟨_,by omega,t,p⟩

theorem Suffix.take (inv : Suffix X cut (k+1) best) (j : Fin w)
    (id : j.val=k) (live : X.live j=true) (below : rank X j<cut) :
    Suffix X cut k k := by
  subst k
  refine ⟨j.isLt.le,?_,fun _ hi _ => hi,.inr ⟨j,le_rfl,live,rfl⟩⟩
  intro i hi t
  rcases eq_or_lt_of_le hi with eq|lt
  · exact Fin.ext eq ▸ below
  · exact inv.top i lt t

theorem Suffix.close (inv : Suffix X cut k best)
    (inc : Ascending A side w X.pos) (bound : k≤first A side w X.pos cut) :
    best=first A side w X.pos cut := by
  apply Nat.le_antisymm
  · rcases first_spec (A:=A) (side:=side) (w:=w) (pos:=X.pos) (k:=cut) with f|⟨v,hv,_,eq⟩
    · rcases inv.src with e|⟨i,_,_,e⟩
      · omega
      · have := i.isLt;omega
    · obtain ⟨i,live,rfl⟩ := X.covers _ hv
      rw [X.index] at eq
      exact (inv.min i (by omega) live).trans eq.ge
  · rcases inv.src with e|⟨i,hi,live,e⟩
    · exact first_le.trans_eq e.symm
    · have hit := (inc.top (k:=cut) (X.hits i live)).mp (inv.top i hi live)
      rwa [X.index,←e] at hit

theorem Suffix.stuck (inv : Suffix X cut (k+1) best)
    (inc : Ascending A side w X.pos) (j : Fin w) (id : j.val=k)
    (live : X.live j=true) (above : cut≤rank X j) :
    best=first A side w X.pos cut := by
  have no := mt (inc.top (k:=cut) (X.hits j live)).mpr (Nat.not_lt.mpr above)
  rw [X.index] at no
  exact inv.close inc (by omega)

end WMI.Search.Build.Band.Seek
