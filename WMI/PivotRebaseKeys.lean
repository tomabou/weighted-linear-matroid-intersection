import WMI.PivotRebaseEndpoint
import WMI.GXEditStage

/-!
# The physical endpoint order used by both the editor and the reporter

The double/reset commands write the pair of records at permanent
label indices. This file identifies the result directly with the
accepted-event editor input on the next epoch. Repricing and report
read the same records; there is no rearrangement or shadow key array.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace WMI.GX
open WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n d i g h y : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}
  {u : Solver.Phase m} {f : V (Solver.Ground n r) r → Bool}
  {B : Twin.Book F r n}

abbrev Official (B : Twin.Book F r n) (u : Solver.Phase m) :=
  Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B u

abbrev keybase (r n : ℕ) := (First.layout r n).key

theorem inventory (n r : ℕ) : (Solver.labels n r).Nodup := by
  rw [Solver.labels,List.nodup_append]
  exact ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective,by
      intro x hx y hy e
      subst y
      cases x <;> simp at *⟩

theorem official (ha : a.admissible d) (A : Official B u) (H : Stamp u) :
    Edit.Aligned u.p u.q.labels := by
  have align := Edit.aligned_first r Solver.cover (inventory n r)
  intro j z hz
  rw [H.labels] at hz
  rw [A.tags]
  exact (Search.SeedRAM.ColdStart.tags ha z).symm.trans (align _ _ hz)

theorem Marks.of_initial (ha : a.admissible d) (A : Official B u) (H : Stamp u)
    (old : Edit.Initial u s (keybase r n) f) : Marks u s := by
  have addr := official ha A H
  have key (v : V (Solver.Ground n r) r) := (old _ (Edit.old u f v)
    (by rw [List.getElem?_map,addr.exists_at u.q.hl v];rfl)).1
  constructor
  · intro j
    have hx := key (false,.inl j)
    rw [A.tags] at hx
    change Signed.dec (s.mem (word b (keybase r n + 4*(2*Prepare.idx j+0)))) = u.x (.inl j) at hx
    rw [show 4*(2*Prepare.idx j+0)=8*Prepare.idx j by omega] at hx
    exact hx
  · intro j
    have hx := key (true,.inl j)
    rw [A.tags] at hx
    change Signed.dec (s.mem (word b (keybase r n + 4*(2*Prepare.idx j+1)))) = -u.y (.inl j) at hx
    rw [show keybase r n+4*(2*Prepare.idx j+1)=keybase r n+8*Prepare.idx j+4 by omega] at hx
    exact hx

theorem initial_of_output {dist : V (Solver.Ground n r) r → ℕ}
    (H : Output u.p u.q.labels u.x u.y dist s (keybase r n)) :
    Edit.Initial u s (keybase r n) (fun _ => false) := by
  apply same_old (d:=dist)
  intro j w hw
  obtain ⟨hj,hj'⟩ := List.getElem?_eq_some_iff.mp hw
  subst w
  have hc := Rank.tape_at H ⟨j,hj⟩
  exact ⟨hc.price,hc.priority,hc.edited⟩

def KeyPair (s : State b) (m : Match a d (i+1)) (j : Label r n) :=
  Adjust.At s (keybase r n+8*Boot.idx j) ⟨⟨(initial m).x j,1,false⟩,0⟩ ∧
  Adjust.At s (keybase r n+8*Boot.idx j+4) ⟨⟨-(initial m).y j,0,false⟩,0⟩

theorem KeyPair.kept {j : Label r n} (H : KeyPair s m j)
    (fit : Slots.base r n+10*r<2^b) (fr : Low s t r n) : KeyPair t m j := by
  have := Boot.idx_lt j
  have eq (a : ℕ) (ha : a<Slots.base r n+10*r) : t.mem (word b a)=s.mem (word b a) :=
    fr _ (by rw [word_exact (ha.trans fit)];exact ha)
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals rw [eq _ (by simp only [keybase,First.layout,Slots.base];omega)]
  · exact H.1.price
  · exact H.1.priority
  · exact H.1.distance
  · exact H.1.edited
  · exact H.2.price
  · exact H.2.priority
  · exact H.2.distance
  · exact H.2.edited

theorem Armed.pairs (H : Armed P ha hb y m s) (C : Config P n b) : ∀ j, KeyPair s m j := by
  have fit := Seed.space ha.1 (C.low ha).2
  cases H.scalar with
  | cold R =>
    have I := Boot.image ha R fit.2.2.2 (C.alphabet.trans Nat.lt_two_pow_self.le)
    exact I.keys
  | warm R fr => exact fun j => KeyPair.kept (R.keys j) fit.1 fr

theorem Armed.keys (H : Armed P ha hb y m s) (C : Config P n b) :
    Edit.Initial (initial m) s (keybase r n) (fun _ => false) := by
  have tags := Rebase.aligned ha m
  have assoc := Edit.aligned_first r Solver.cover (inventory n r)
  intro j e he
  rw [List.getElem?_map] at he
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
  have id : Edit.recordId v.1 ((initial m).p.tag v.2) = j := assoc.loc hv
  rw [tags.tags] at id
  have pair := H.pairs C v.2
  rcases v with ⟨_|_,z⟩
  · change 2*Boot.idx z+0 = j at id
    rw [show keybase r n+4*j = keybase r n+8*Boot.idx z by omega]
    exact ⟨pair.1.price,pair.1.priority,pair.1.edited⟩
  · change 2*Boot.idx z+1 = j at id
    rw [show keybase r n+4*j = keybase r n+8*Boot.idx z+4 by omega]
    exact ⟨pair.2.price,pair.2.priority,pair.2.edited⟩

end WMI.PivotCache.Rebase
