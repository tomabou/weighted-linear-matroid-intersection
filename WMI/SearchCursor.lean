import WMI.SearchHungarian

/-!
# A monotone cursor for the roots of one Step

A successful route ending at the singleton in slot i certifies a
completed return for each earlier singleton slot. These returns permit
the next run to start at i+1, rather than rescanning the old roots.
-/
namespace WMI.Search.Cut.Frozen
open Stack

variable {f : Frozen} {a b : List Seed} {m n : Marks} {es tail : List Event}

theorem Roots.split_at (h : f.Roots (a ++ b) m es n) :
    ∃ u l r, f.Roots a m l u ∧ f.Roots b u r n ∧ es = l ++ r := by
  induction a generalizing m es with
  | nil => exact ⟨m,[],es,.nil _,h,rfl⟩
  | cons z a ih =>
    rcases z with ⟨serial,v⟩
    rw [List.cons_append] at h
    cases h with
    | next first rest =>
      obtain ⟨u,l,r,h₁,h₂,rfl⟩ := ih rest
      exact ⟨u,_,r,.next first h₁,h₂,by simp⟩

theorem trim_prefix {e : Event} (he : e ∈ trim (es ++ tail)) (ha : e ∉ es) :
    es <+: trim (es ++ tail) := by
  induction es with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at ha
    rw [List.cons_append,trim,List.mem_cons] at he
    have h := he.resolve_left ha.1
    by_cases hx : cost x = .win
    · simp [hx] at h
    rw [ite_eq_right hx] at h
    obtain ⟨l,hl⟩ := ih h ha.2
    exact ⟨l,by simp only [List.cons_append,trim,ite_eq_right hx,hl]⟩

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority.Sheet
open WMI.Search WMI.Search.Cut

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ : ℕ}
variable [DecidableEq E] [DecidableEq K]
variable (q : Sheet p s x y Δ F₀ F₁)

def seedAt (i : Fin r) : Option Seed :=
  match s.b₀ i with
  | .inr j => some (i.val, q.graph.part (.source false (p.tag (.inr j))))
  | .inl _ => none

def past (lo : ℕ) : List Seed := ((List.finRange r).take lo).filterMap q.seedAt

def live (lo : ℕ) : List Seed := ((List.finRange r).drop lo).filterMap q.seedAt

theorem seed_split (lo : ℕ) : p.seeds s q.graph = q.past lo ++ q.live lo := by
  rw [past,live,← List.filterMap_append,List.take_append_drop]
  rfl

theorem past_iff {lo : ℕ} {a : Seed} :
    a ∈ q.past lo ↔ ∃ i k : Fin r, i.val < lo ∧ s.b₀ i = .inr k ∧
      a = (i.val,q.graph.part (.source false (p.tag (.inr k)))) := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp h
    obtain ⟨u,hu,eq⟩ := List.mem_iff_getElem.mp hi
    have hl : i.val < lo := by
      rw [← eq,List.getElem_take,List.getElem_finRange]
      rw [List.length_take] at hu
      exact (lt_min_iff.mp hu).1
    cases hk : s.b₀ i with
    | inl => simp [seedAt,hk] at he
    | inr k =>
      simp only [seedAt,hk,Option.some.injEq] at he
      exact ⟨i,k,hl,hk,he.symm⟩
  · rintro ⟨i,k,hl,hk,rfl⟩
    refine List.mem_filterMap.mpr ⟨i,?_,by simp [seedAt,hk]⟩
    refine List.mem_iff_getElem.mpr ⟨i.val,by simp [hl],?_⟩
    rw [List.getElem_take,List.getElem_finRange]
    rfl

theorem live_iff {lo : ℕ} {a : Seed} :
    a ∈ q.live lo ↔ ∃ i k : Fin r, lo ≤ i.val ∧ s.b₀ i = .inr k ∧
      a = (i.val,q.graph.part (.source false (p.tag (.inr k)))) := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp h
    obtain ⟨u,hu,eq⟩ := List.mem_iff_getElem.mp hi
    have hl : lo ≤ i.val := by
      rw [← eq,List.getElem_drop,List.getElem_finRange]
      exact Nat.le_add_right _ _
    cases hk : s.b₀ i with
    | inl => simp [seedAt,hk] at he
    | inr k =>
      simp only [seedAt,hk,Option.some.injEq] at he
      exact ⟨i,k,hl,hk,he.symm⟩
  · rintro ⟨i,k,hl,hk,rfl⟩
    refine List.mem_filterMap.mpr ⟨i,?_,by simp [seedAt,hk]⟩
    refine List.mem_iff_getElem.mpr ⟨i.val - lo,by simp; omega,?_⟩
    rw [List.getElem_drop,List.getElem_finRange]
    exact Fin.ext (Nat.add_sub_of_le hl)

theorem no_mate {i k : Fin r} (hi : s.b₀ i = .inr k) :
    q.graph.mate true (p.tag (.inr k)) ≠ true := by
  intro hm
  exact not_mate_seed q.hp q.ht q.hl q.mask q.cut hm _
    (p.seed_mem s q.graph _ _ hi) (forgot _ _)

omit [DecidableEq E] [DecidableEq K] in
include q in
theorem slot_unique {i j k t : Fin r} (hi : s.b₀ i = .inr k) (hj : s.b₀ j = .inr t)
    (he : p.tag (.inr k) = p.tag (.inr t)) : i = j := by
  apply basic_inj p q.v₀
  simp only [q.grid.left,hi,hj,he]

theorem earlier {cap : ℕ} {es : List Event} (hr : 0 < r) (run : q.phase cap es)
    {i z : Fin r} (hi : s.b₀ i = .inr z) (entered : Event.enter false (p.tag (.inr z)) ∈ es)
    {j k : Fin r} (hj : s.b₀ j = .inr k) (lt : j.val < i.val) :
    Event.ret (.source false (p.tag (.inr k))) ∈ es := by
  obtain ⟨all,n,tr,_,eq⟩ := doubling_whole q.hp q.ht q.hl q.mask q.cut hr run
  change q.graph.Roots (p.seeds s q.graph) ([],[]) all n at tr
  rw [q.seed_split i.val] at tr
  obtain ⟨u,l,b,pre,_,rfl⟩ := tr.split_at
  have hj' := pre.returned _ ((q.past_iff).mpr ⟨j,k,lt,hj,rfl⟩)
  simp only [forgot] at hj'
  rw [eq] at entered ⊢
  refine (Frozen.trim_prefix entered ?_).subset hj'
  intro h
  have allow : ∀ a ∈ q.past i.val, q.graph.Enabled
      (fun g => g ≠ p.tag (.inr z)) (Stack.forget a.2) := by
    intro a ha
    obtain ⟨a,b,hlt,hs,rfl⟩ := q.past_iff.mp ha
    simp only [forgot]
    exact .inl ⟨rfl,fun he => (ne_of_lt hlt) (congrArg Fin.val (q.slot_unique hs hi he))⟩
  rcases pre.enabled allow h with ⟨_,hne⟩|⟨hm,_⟩
  · exact hne rfl
  · exact q.no_mate hi hm

theorem earlier_winner {cap : ℕ} {es : List Event} {ps : List Stack.Exchange}
    (hr : 0 < r) (run : q.phase cap es) (hit : ∃ e ∈ es, cost e = .win)
    (parsed : Stack.exchanges es = some ps) {i z : Fin r}
    (hi : s.b₀ i = .inr z)
    (root : (Stack.back ps.reverse).reverse.head? = some (.source false (p.tag (.inr z))))
    {j k : Fin r} (hj : s.b₀ j = .inr k) (lt : j.val < i.val) :
    Event.ret (.source false (p.tag (.inr k))) ∈ es := by
  obtain ⟨_,play⟩ := q.winning_play hr run hit parsed
  have hv := List.mem_reverse.mp (List.mem_of_mem_head? root)
  exact q.earlier hr run hi ((play.issued hv).resolve_left (by simp)) hj lt

end WMI.GX.Net.Priority.Sheet
