import WMI.SearchTreeModes
import WMI.SearchCutoffCanonical

/-! The predecessor sweep consumes the real raw-priority and directed
mate tapes. Its point list is a logical view of the native radix order,
not an additional runtime table. -/
namespace WMI.Search.Build.ModeInput
open WMI.RAM WMI.GX WMI.GX.Net WMI.Search.LeafCursor
open WMI.GX.Net.Physical.Book.Link
noncomputable section
variable {b r : ℕ} {E K F₀ F₁ : Type} [Field K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Priority.Stage c F₀ F₁} {mask : V E r → Bool} {dist : V E r → ℕ}
variable {s t : State b} {p a mate : ℕ}

def entries (A : Priority.Stage c F₀ F₁) (mask : V E r → Bool) (dist : V E r → ℕ) :=
  Cuts.entries A.p A.q.labels A.x A.y mask dist

def labelAt (A : Priority.Stage c F₀ F₁) (mask : V E r → Bool) (dist : V E r → ℕ)
    (j : Fin (entries A mask dist).length) : V E r :=
  (ordered A.p A.q.labels)[j.val]'(by simpa only [entries,Cuts.entries,List.length_map] using j.isLt)

theorem labelAt_some (j : Fin (entries A mask dist).length) :
    (ordered A.p A.q.labels)[j.val]?=some (labelAt A mask dist j) :=
  List.getElem?_eq_getElem _

theorem raw_label (j : Fin (entries A mask dist).length) :
    Rank.rawAt (entries A mask dist) j=A.p.t (labelAt A mask dist j).1 (A.p.tag (labelAt A mask dist j).2) := by
  change ((ordered A.p A.q.labels).map (record A.p A.x A.y mask dist))[j.val].key.t=_
  rw [List.getElem_map]
  rfl

theorem labels_cover (i : Bool) (z : E ⊕ Fin r) :
    ∃ j : Fin (entries A mask dist).length, labelAt A mask dist j = (i,z) := by
  let seq := ordered A.p A.q.labels
  have H : (i,z)∈seq := all A.p A.q.hl _
  obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp H
  have low := List.getElem?_eq_some_iff.mp h
  obtain ⟨J,_⟩ := low
  refine ⟨⟨j,by simpa only [entries,Cuts.entries,List.length_map] using J⟩,?_⟩
  exact Option.some.inj ((labelAt_some _).symm.trans h)

variable [DecidableEq E]

def pointAt (A : Priority.Stage c F₀ F₁) (mask : V E r → Bool) (dist : V E r → ℕ)
    (j : Fin (entries A mask dist).length) :=
  point A (labelAt A mask dist j).1 (labelAt A mask dist j).2

theorem pointAt_idx (alin : Edit.Aligned A.p A.q.labels) (j : Fin (entries A mask dist).length) :
    (pointAt A mask dist j).idx=j.val :=
  alin.loc (labelAt_some j)

omit [DecidableEq E] in
theorem read_tier (old : Emit.Old s a (entries A mask dist)) (j : Fin (entries A mask dist).length) :
    s.mem (word b (a+1+4*j.val)) = word b (Rank.rawAt (entries A mask dist) j) := by
  have val := (old j.val (entries A mask dist)[j] (List.getElem?_eq_getElem j.isLt)).2.1
  rw [show a+1+4*j.val=a+4*j.val+1 by omega]
  exact (word_round _).symm.trans (congrArg (word b) val)

def MateReads (s : State b) (A : Priority.Stage c F₀ F₁) (a : ℕ) :=
  ∀ i z, s.mem (word b (a+(2*A.p.tag z+i.toNat)))=word b ((gate A i z).toNat)

theorem pointAt_words (old : Emit.Old s a (entries A mask dist)) (mateRead : MateReads s A mate)
    (alin : Edit.Aligned A.p A.q.labels) (j : Fin (entries A mask dist).length) :
    s.mem (word b (a+1+4*(pointAt A mask dist j).idx))=word b (pointAt A mask dist j).tier ∧
    s.mem (word b (a+1+4*(pointAt A mask dist j).alt))=word b (pointAt A mask dist j).opposite ∧
    s.mem (word b (mate+(pointAt A mask dist j).idx))=word b (pointAt A mask dist j).mate.toNat := by
  let z := labelAt A mask dist j
  obtain ⟨k,hk⟩ := labels_cover (A:=A) (mask:=mask) (dist:=dist) (!z.1) z.2
  have hAlt : (pointAt A mask dist j).alt=k.val := by
    rw [←pointAt_idx alin k]
    change 2*A.p.tag z.2+(!z.1).toNat = 2*A.p.tag (labelAt A mask dist k).2 +
      (labelAt A mask dist k).1.toNat
    rw [hk]
  refine ⟨?_,?_,mateRead z.1 z.2⟩
  · rw [pointAt_idx alin j,read_tier old j,raw_label]
    rfl
  · rw [hAlt,read_tier old k,raw_label,hk]
    rfl

structure Ready (A : Priority.Stage c F₀ F₁) (s : State b) (p a mate : ℕ) (pts : List Native.Point) : Prop where
  input : Native.Input s p (a+1) mate pts
  sorted : pts.Pairwise (fun x y => x.rank≤y.rank)
  unique : pts.Pairwise (fun x y => x.idx≠y.idx)
  coverage : ∀ i z, point A i z∈pts
  source : ∀ x∈pts, ∃ i z, x=point A i z

theorem ready (old : Emit.Old s a (entries A mask dist)) (mateRead : MateReads s A mate)
    (alin : Edit.Aligned A.p A.q.labels) (orderedTape : Rank.ByPriority s p (entries A mask dist)) :
    ∃ pts : List Native.Point, pts.length=(entries A mask dist).length ∧ Ready A s p a mate pts := by
  obtain ⟨ord,mono,sorted⟩ := orderedTape
  let gen := pointAt A mask dist ∘ ord
  let pts := List.ofFn gen
  have count : pts.length=(entries A mask dist).length := List.length_ofFn
  have I : ∀ j : Fin pts.length, pts[j] = gen (finCongr count j) := by
    intro j
    change (List.ofFn gen)[j.val]'(by exact j.isLt)=_
    rw [List.getElem_ofFn]
    rfl
  refine ⟨pts,count,⟨?_,?_,?_,?_,?_⟩⟩
  · intro j
    rw [I]
    let k := finCongr count j
    have H := pointAt_words old mateRead alin (ord k)
    exact ⟨(sorted k).trans (congrArg (word b) (pointAt_idx alin (ord k)).symm),H.1,H.2.1,H.2.2⟩
  · rw [List.pairwise_ofFn]
    intro j k jk
    have h := mono jk.le
    change 2*(pointAt A mask dist (ord j)).tier≤2*(pointAt A mask dist (ord k)).tier
    have H : (pointAt A mask dist (ord j)).tier=Rank.rawAt (entries A mask dist) (ord j) :=
      (raw_label (ord j)).symm
    have K : (pointAt A mask dist (ord k)).tier=Rank.rawAt (entries A mask dist) (ord k) :=
      (raw_label (ord k)).symm
    rw [H,K]
    exact Nat.mul_le_mul_left 2 h
  · rw [List.pairwise_ofFn]
    intro j k jk
    change (pointAt A mask dist (ord j)).idx≠(pointAt A mask dist (ord k)).idx
    rw [pointAt_idx alin _,pointAt_idx alin _]
    exact fun h => (ne_of_lt jk) (ord.injective (Fin.ext h))
  · intro i z
    obtain ⟨j,h⟩ := labels_cover (A:=A) (mask:=mask) (dist:=dist) i z
    apply List.mem_ofFn.mpr
    refine ⟨ord.symm j,?_⟩
    change pointAt A mask dist (ord (ord.symm j))=_
    simp only [Equiv.apply_symm_apply,pointAt,h]
  · intro x hx
    obtain ⟨j,h⟩ := List.mem_ofFn.mp hx
    exact ⟨_,_,h.symm⟩

theorem Ready.pointsFit {pts : List Native.Point} {N : ℕ}
    (h : Ready A s p a mate pts) (tags : ∀ z, A.p.tag z<N) (small : 2*A.q.top+1<2^b) :
    ∀ x∈pts, x.tag<N ∧ x.rank<2^b ∧ x.other<2^b := by
  intro x hx
  obtain ⟨i,z,rfl⟩ := h.source x hx
  have H := A.bound i z
  have J := A.bound (!i) z
  refine ⟨tags z,?_,?_⟩
  · change 2*A.p.t i (A.p.tag z)<2^b;omega
  · change 2*A.p.t (!i) (A.p.tag z)+1<2^b;omega

theorem Ready.modeImage {G : Grid b} {ds : List ℕ} {pts : List Native.Point} {u d : ℕ}
    (h : Ready A s p a mate pts)
    (S : Native.Stream s p pts.length (a+1) G.atoms G.ranks mate)
    (B : Native.Round s u ds 0) (T : Tape s u ds)
    (R : Native.Space b p (a+1) mate G.atoms G.ranks u G.n pts ds)
    (ordered : ds.Pairwise (·≤·)) (tags : ∀ z, A.p.tag z<G.n)
    (small : 2*A.q.top+1<2^b) (ranks : G.ranks+32*G.n≤d) (modes : G.atoms+32*G.n≤d) :
    ∃ t tick, Exec Native.scan s tick t ∧ tick≤1+76*pts.length+9*ds.length ∧
      ModeImage G t d A ds pts ∧ Native.FinalFrame s t G.atoms G.ranks pts := by
  obtain ⟨t,k,E,w,I,F⟩ := Native.start S h.input B T R ordered h.sorted h.unique
  exact ⟨t,k,E,w,⟨I,h.coverage,tags,small,ranks,modes⟩,F⟩

end
end WMI.Search.Build.ModeInput
