import WMI.GXAtlasRow

/-!
# A complete oriented sweep and a sparse write frame

The input is the corresponding contiguous segment of a forward
permutation. Sparse write framing allows the second sweep to fill in
the other role and the second side to interleave the same tag array.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM Rank
variable {b f m w i n p j : ℕ} {s t u : State b} {a : Bank} {ys : List ℕ}

def Except (s t : State b) (p : ℕ) (side : Bool) (ys : List ℕ) : Prop :=
  ∀ x, (∀ y ∈ ys, x.val < cell p side y ∨ cell p side y+4 ≤ x.val) → t.mem x = s.mem x

structure Painted (s : State b) (p n m w : ℕ) (a : Bank) (i : ℕ) (ys : List ℕ) : Prop where
  entry : ∀ k j, ys[k]? = some j → Mark s p n m w a (i+k) j

theorem Mark.keep (h : Mark s p n m w a i j) (fit : cell p a.1 j+4 < 2^b)
    (keep : ∀ x, cell p a.1 j ≤ x.val → x.val < cell p a.1 j+4 → t.mem x = s.mem x) :
    Mark t p n m w a i j := by
  have read (d : ℕ) (hd : d < 4) :
      t.mem (word b (cell p a.1 j+d)) = s.mem (word b (cell p a.1 j+d)) :=
    keep _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)
  exact ⟨(read 0 (by decide)).trans h.addr,(read 1 (by decide)).trans h.lane,
    (read 2 (by decide)).trans h.left,(read 3 (by decide)).trans h.right⟩

theorem Except.mark {v : Bool} (fr : Except s t p v ys) (h : Mark s p n m w a i j)
    (fit : cell p a.1 j+4 < 2^b) (apart : v ≠ a.1 ∨ j ∉ ys) : Mark t p n m w a i j := by
  apply h.keep fit
  intro x lo hi
  apply fr
  intro y hy
  unfold cell at *
  by_cases e : v = a.1
  · subst v
    have ne : j ≠ y := by rintro rfl;exact (apart.resolve_left (not_not.mpr rfl)) hy
    omega
  · have hj : a.1.toNat ≤ 1 := by cases a.1 <;> decide
    have hv : v.toNat ≤ 1 := by cases v <;> decide
    by_cases eq : y=j
    · have : a.1.toNat ≠ v.toNat := by
        revert e
        cases a.1 <;> cases v <;> decide
      omega
    · omega

theorem Except.frame (h : Except s t p a.1 ys) (bounded : ∀ j ∈ ys, j < n) :
    Frame s t p (8*n) := by
  intro x hx
  apply h
  intro j hj
  have := bounded _ hj
  have : a.1.toNat ≤ 1 := by cases a.1 <;> decide
  unfold cell;omega

theorem walk (hd : Head s p n a) (cur : Cursor s f ys.length m w i)
    (labels : Words s f ys) (nd : ys.Nodup)
    (room : ∀ j ∈ ys, cell p a.1 j+4 < 2^b)
    (endPtr : f+ys.length ≤ p) (limit : p < 2^b) (hn : n < 2^b) :
    ∃ t k, Exec (.loop 31 (update a.1)) s k t ∧ k ≤ 24*ys.length+1 ∧
      Painted t p n m w a i ys ∧ Except s t p a.1 ys := by
  induction ys generalizing i f s with
  | nil =>
    exact ⟨s,1,.stop cur.rest,by simp,⟨by simp⟩,fun _ _ => rfl⟩
  | cons y ys ih =>
    rw [List.length_cons] at cur endPtr ⊢
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,src⟩ := labels.head
    have space := room y (by simp)
    obtain ⟨u,k,e,hk,mark,fr,new,head⟩ :=
      applyRow hd cur src hn hy space (by omega)
    have tail : Words u (f+1) ys := labels.tail.keep (by omega) (by
      intro x _ hx
      apply fr
      unfold cell;omega)
    obtain ⟨t,l,et,hl,pt,ft⟩ := ih head new tail nd'
      (fun j hj => room j (List.mem_cons_of_mem _ hj)) (by omega)
    have pos : s.reg 31 ≠ word b 0 := by
      rw [cur.rest];exact nonzero (by omega) (by omega)
    refine ⟨_,_,.more pos e et,by omega,⟨?_⟩,?_⟩
    · intro j v hj
      cases j with
      | zero =>
        obtain rfl := Option.some.inj (show some y = some v from hj)
        exact ft.mark mark space (.inr fresh)
      | succ j =>
        rw [show i+j.succ = i+1+j by omega]
        exact pt.entry j v hj
    · intro x hx
      exact (ft x (fun y hy => hx _ (List.mem_cons_of_mem _ hy))).trans (fr x (hx y (by simp)))

end WMI.GX.Net.Physical.Book.Link.Build.Atlas
