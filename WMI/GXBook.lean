import WMI.GXSector

/-!
# Relating a single logical array to the four segmented arrays

Both selectors and all relaxations now use the same directory.
The free segment uses the argument order of the actual labels list;
the basic segment is in dictionary slot order.
-/
namespace WMI.GX.Net.Physical
open WMI.RAM Lane Lane.Stream

structure Book (E K : Type) (r b : ℕ) where
  labels : List E
  cover : ∀ e, e ∈ labels
  unique : labels.Nodup
  left : Layout (E ⊕ Fin r) E K r
  right : Layout (E ⊕ Fin r) E K r
  space : Space labels.length r b

namespace Book

variable {E K : Type} {r b : ℕ} (g : Book E K r b)
def side : Bool → Layout (E ⊕ Fin r) E K r
  | false => g.left
  | true => g.right

def group (a : Bank) : List (V E r) :=
  if a.2 then g.labels.map (fun j => (a.1,(g.side a.1).free j))
  else (List.finRange r).map (fun i => (a.1,(g.side a.1).basic i))

theorem group_size (a : Bank) : (g.group a).length = extent g.labels.length r a := by
  unfold group extent
  split <;> simp

theorem grouped :
    order g.left g.right g.labels =
      (g.group (false,false) ++ g.group (false,true)) ++
      (g.group (true,false) ++ g.group (true,true)) := by
  simp [order,slots,group,side,Function.comp_def]

variable [DecidableEq E]
def pos (v : V E r) : Bank × ℕ :=
  match (g.side v.1).labels.symm v.2 with
  | .inl i => ((v.1,false),i.val)
  | .inr j => ((v.1,true),g.labels.idxOf j)

theorem basic (u : Bool) (i : Fin r) :
    g.pos (u,(g.side u).basic i) = ((u,false),i.val) := by
  simp [pos,Layout.basic]

theorem free (u : Bool) (j : E) :
    g.pos (u,(g.side u).free j) = ((u,true),g.labels.idxOf j) := by
  simp [pos,Layout.free]

theorem valid (v : V E r) : (g.pos v).2 < extent g.labels.length r (g.pos v).1 := by
  rcases v with ⟨u,l⟩
  obtain ⟨i|j,rfl⟩ := (g.side u).labels.surjective l
  · change (g.pos (u,(g.side u).basic i)).2 < extent g.labels.length r (g.pos (u,(g.side u).basic i)).1
    rw [g.basic]
    exact i.isLt
  · change (g.pos (u,(g.side u).free j)).2 < extent g.labels.length r (g.pos (u,(g.side u).free j)).1
    rw [g.free]
    exact List.idxOf_lt_length_iff.mpr (g.cover j)

theorem value (v : V E r) : (g.group (g.pos v).1)[(g.pos v).2]? = some v := by
  rcases v with ⟨u,l⟩
  obtain ⟨i|j,rfl⟩ := (g.side u).labels.surjective l
  · change (g.group (g.pos (u,(g.side u).basic i)).1)[(g.pos (u,(g.side u).basic i)).2]? =
      some (u,(g.side u).basic i)
    rw [g.basic]
    simp [group]
  · change (g.group (g.pos (u,(g.side u).free j)).1)[(g.pos (u,(g.side u).free j)).2]? =
      some (u,(g.side u).free j)
    rw [g.free]
    have h := List.idxOf_lt_length_iff.mpr (g.cover j)
    simp [group,List.getElem?_eq_getElem h,List.getElem_idxOf h]

theorem injective : Function.Injective g.pos := by
  intro v u he
  have hv := g.value v
  rw [he,g.value] at hv
  exact (Option.some.inj hv).symm

theorem lookup (a : Bank) (j : ℕ) (hj : j < (g.group a).length) :
    g.pos (g.group a)[j] = (a,j) := by
  rcases a with ⟨u,k⟩
  cases k
  · simp only [group,Bool.false_eq_true,ite_false,List.getElem_map]
    simp only [g.basic,List.getElem_finRange]
    rfl
  · simp only [group,ite_true,List.getElem_map]
    simp only [g.free,g.unique.idxOf_getElem]

def directory : Mate.Directory E r b where
  addr v := g.space.addr (g.pos v).1 (g.pos v).2
  lane v := lane g.space.positive (g.pos v).2
  fits v := g.space.fits _ (g.valid v)
  apart u v h := g.space.lane_sep (g.valid u) (g.valid v) (fun e => h (g.injective e))

variable {g} {st t : State b} {d d' : V E r → ℕ}

theorem represented (img : Mate.Image g.directory st d) (a : Bank)
    (j : ℕ) (hj : j < (g.group a).length) :
    At (g.space.plan a) st g.space.positive j 103 (d (g.group a)[j]) := by
  have hv := img (g.group a)[j]
  simp only [directory,g.lookup _ _ hj] at hv
  rw [At,g.space.head]
  exact hv

theorem change_one {a : Bank} (img : Mate.Image g.directory st d)
    (changed : ∀ v, d' v ≠ d v → (g.pos v).1 = a)
    (fr : ∀ x : Word b, x.val < g.space.lo a ∨ g.space.hi a ≤ x.val → t.mem x = st.mem x)
    (updated : ∀ j (hj : j < (g.group a).length),
      At (g.space.plan a) t g.space.positive j 103 (d' (g.group a)[j])) :
    Mate.Image g.directory t d' := by
  intro v
  by_cases h : (g.pos v).1 = a
  · subst a
    have valid : (g.pos v).2 < (g.group (g.pos v).1).length := by
      rw [g.group_size];exact g.valid v
    have he := g.value v
    rw [List.getElem?_eq_getElem valid,Option.some.injEq] at he
    have hx := updated _ valid
    rw [he,At,g.space.head] at hx
    exact hx
  · have hv : d' v = d v := by by_contra hn;exact h (changed _ hn)
    have l := img v
    rw [hv]
    refine ⟨l.1,?_⟩
    intro j hj
    have hs := g.directory.fits v
    have hu := g.space.inside (g.pos v).1 (g.valid v)
    have he := g.space.sep h
    rw [fr _ ?_]
    · exact l.2 j hj
    · rw [word_exact (by omega)]
      change g.space.addr (g.pos v).1 (g.pos v).2 + j < _ ∨
        _ ≤ g.space.addr (g.pos v).1 (g.pos v).2 + j
      omega

end Book
end WMI.GX.Net.Physical
