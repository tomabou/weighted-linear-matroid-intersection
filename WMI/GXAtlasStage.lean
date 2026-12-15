import WMI.GXAtlasFlags

/-!
# Assembling the packed restart's directory from a numerical snapshot

The canonical free-slot enumeration is the solver's own ordered sum
of finite ranges. Looking up physical tags uses exactly the two live
forward maps of the numerical execution. There is no second pair of
permutations supplied to the coordinate program.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM WMI.Contract WMI.Cost WMI.Cost.Trace WMI.GX.Net.Priority
open WMI.PivotCache

variable {F : Type} [Field F] {r n b q g h d i p : ℕ}
variable {s : State b} {e : F ≃ Fin q} {hb : logUnit n ≤ b}
variable {A : Problem F r n} {m : Match A d (i+1)} {u : Solver.Phase m}
variable {B : Twin.Book F r n}
variable {nd : u.q.labels.Nodup} {space : Space u.q.labels.length r b}

def sources (r n : ℕ) (x : Bool) := SlotsInit.index x r n

theorem aligned_free {j : ℕ} {z : Solver.Ground n r}
    (h : (Solver.labels n r)[j]? = some z) : (finSumFinEquiv z).val = j := by
  rw [Solver.labels] at h
  by_cases lt : j < n
  · rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map,
       List.getElem?_eq_getElem (by simpa using lt),List.getElem_finRange,
       Option.map_some,Option.some.injEq] at h
    subst z
    rfl
  · rw [List.getElem?_append_right (by simp;omega),List.length_map,List.length_finRange,
       List.getElem?_map] at h
    have he : j-n < (List.finRange r).length := by
      by_contra! hn;rw [List.getElem?_eq_none hn] at h;contradiction
    rw [List.getElem?_eq_getElem he,List.getElem_finRange,Option.map_some,Option.some.injEq] at h
    subst z
    change n+(j-n)=j
    omega

theorem table_ready (cache : Twin.Present e B s hb g h) (maps : Agrees B u)
    (stamp : Rebase.Stamp u) (fit : Seed.cols r n < 2^b)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) :
    Present s (tags (u.book nd space) u.p) r (sources r n) := by
  intro a j x hx
  let book := u.book nd space
  rcases a with ⟨side,free⟩
  cases free
  · change (((List.finRange r).map (fun i => (side,(book.side side).basic i))).map
      (fun v => u.p.tag v.2))[j]? = some x at hx
    rw [List.getElem?_map,List.getElem?_map] at hx
    have hj : j < (List.finRange r).length := by
      by_contra! h;rw [List.getElem?_eq_none h] at hx;contradiction
    rw [List.getElem?_eq_getElem hj,List.getElem_finRange,Option.map_some,
      Option.map_some,Option.some.injEq] at hx
    subst x
    let l : Fin r := ⟨j,by simpa using hj⟩
    have hi : (book.side side).basic l = basis u side l := by
      cases side
      · exact congrFun u.q.grid.left l
      · exact congrFun u.q.grid.right l
    change u.p.tag ((book.side side).basic l) < _ ∧
      s.mem (word b (SlotsInit.index side r n+j)) = word b (u.p.tag ((book.side side).basic l))
    rw [hi]
    exact ⟨by rw [maps.tags];exact (Fin.isLt _).trans fit,Build.forward cache maps side l⟩
  · change ((u.q.labels.map (fun t => (side,(book.side side).free t))).map
      (fun v => u.p.tag v.2))[j]? = some x at hx
    rw [List.getElem?_map,List.getElem?_map,stamp.labels] at hx
    cases he : (Solver.labels n r)[j]? with
    | none => rw [he] at hx;contradiction
    | some z =>
      rw [he,Option.map_some,Option.map_some,Option.some.injEq] at hx
      subst x
      change u.p.tag ((book.side side).free z) < _ ∧
        s.mem (word b (SlotsInit.index side r n+r+j)) = word b (u.p.tag ((book.side side).free z))
      rw [maps.tags]
      refine ⟨(Fin.isLt _).trans fit,?_⟩
      have img := (cache.image side).fwd (.inr (finSumFinEquiv z))
      change s.mem (word b (SlotsInit.index side r n+(r+(finSumFinEquiv z).val))) =
        word b ((B.layout side).free (finSumFinEquiv z)).val at img
      rw [aligned_free he,←Nat.add_assoc] at img
      rw [img]
      cases side
      · rw [maps.left.free];rfl
      · rw [maps.right.free];rfl

theorem dimensions (maps : Agrees B u) (stamp : Rebase.Stamp u)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) (hp : SlotsInit.stop r n ≤ p) :
    Layout (tags (u.book nd space) u.p) p u.q.labels.length r (sources r n) := by
  refine ⟨tag_nodup _ _,tag_length _ _,tag_bound ?_,tag_apart _ _,?_⟩
  · intro z
    change u.p.tag z < u.q.labels.length+r
    rw [maps.tags,stamp.labels,Solver.length]
    have ht := (Seed.index r n z).isLt
    unfold Seed.cols at ht;omega
  · intro a
    rw [tag_length]
    change forward _ _ _ + extent u.q.labels.length r a ≤ _
    rw [stamp.labels,Solver.length]
    unfold forward sources SlotsInit.index extent
    unfold SlotsInit.stop Seed.cols at hp
    unfold Seed.cols
    split_ifs <;> omega

theorem build_directory (cache : Twin.Present e B s hb g h) (maps : Agrees B u)
    (stamp : Rebase.Stamp u) (aligned : Edit.Aligned u.p u.q.labels)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b)
    (hp : SlotsInit.stop r n ≤ p) (fit : p+8*(u.q.labels.length+r) < 2^b)
    (args : Args s p u.q.labels.length r (Lane.planes r) (sources r n) space.dist) :
    ∃ t k, Exec run s k t ∧ k ≤ amount u.q.labels.length r ∧
      Slots (u.book nd space) u.state t p (ordered u.p u.q.labels) ∧
      Frame s t p (8*(u.q.labels.length+r)) ∧
      (∀ j, edits j = false → t.reg j = s.reg j) := by
  have cols : Seed.cols r n < 2^b := by
    rw [stamp.labels,Solver.length] at fit;unfold Seed.cols;omega
  obtain ⟨t,k,e,hk,_,fr,image⟩ := all args (dimensions maps stamp nd space hp)
    (table_ready cache maps stamp cols nd space) fit
  exact ⟨t,k,e,hk,directory aligned image,fr,saved e⟩

end WMI.GX.Net.Physical.Book.Link.Build.Atlas
