import WMI.GXDictBias

/-!
# Identification of the machine's lookup with the GX compressed key

The image of the dictionary is exactly the quotient set of the
current basic prices together with their immediate predecessors.
Because the bias is a strictly increasing translation even on the
predecessor keys, a zero-based array index is the required rank.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Lane
variable {b r : ℕ} {x : ℤ} {xs : List ℕ} {z : Fin r → ℤ}

theorem less_count (ord : xs.Pairwise (· < ·)) {v : ℕ} (h : v ∈ xs) :
    xs.idxOf v = (xs.toFinset.filter (· < v)).card := by
  obtain ⟨l,t,rfl,_⟩ := List.eq_append_cons_of_mem h
  have left : ∀ i ∈ l, i < v := fun i hi =>
    (List.pairwise_append.mp ord).2.2 i hi v (by simp)
  have right := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  have cut : ((l ++ v::t).toFinset.filter (· < v)) = l.toFinset := by
    ext j
    simp only [Finset.mem_filter,List.mem_toFinset,List.mem_append,List.mem_cons]
    constructor
    · rintro ⟨h|h|h,lt⟩
      · exact h
      · omega
      · exact ((right j h).not_gt lt).elim
    · exact fun h => ⟨.inl h,left _ h⟩
  have nodup : l.Nodup :=
    (List.pairwise_append.mp ord).1.imp (fun h => ne_of_lt h)
  rw [cut,List.toFinset_card_of_nodup nodup,
    List.idxOf_append_of_notMem (fun hv => lt_irrefl _ (left _ hv)),
    List.idxOf_cons_self,Nat.add_zero]

def Exact (b : ℕ) (z : Fin r → ℤ) (xs : List ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.toFinset = (table (radix r) z).image (bias b r)

theorem low_end (bounds : ∀ i, Clean b r (z i)) (q : ℤ) (hq : q ∈ table (radix r) z) :
    0 ≤ q + (offset b r : ℤ) := by
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hq
  have hin : q = quotient r (z i) ∨ q = quotient r (z i) - 1 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,quotient] using h
  have := (bounds i).quot.1
  omega

theorem reading (bounds : ∀ i, Clean b r (z i)) (fit : Clean b r x)
    (exactKeys : Exact b z xs) :
    seek (code b r x) 0 (xs.length+1) xs =
      liftKey (table (radix r) z) (quotient r x) := by
  let S := table (radix r) z
  let q := quotient r x
  have nonneg : ∀ y ∈ S, 0 ≤ y + (offset b r : ℤ) := low_end bounds
  have qbound : 1 ≤ q + (offset b r : ℤ) := fit.quot.1
  have inj : Set.InjOn (bias b r) S := by
    intro y hy v hv eq
    have h := nonneg y hy
    have k := nonneg v hv
    unfold bias at eq
    omega
  have whereKey : code b r x ∈ xs ↔ q ∈ S := by
    rw [←List.mem_toFinset,exactKeys.2,Finset.mem_image]
    constructor
    · rintro ⟨y,hy,h⟩
      have := nonneg y hy
      change bias b r y = bias b r q at h
      unfold bias at h
      rwa [show q=y by omega]
    · exact fun h => ⟨q,h,rfl⟩
  have size : xs.length = S.card := by
    rw [←List.toFinset_card_of_nodup (show xs.Nodup from exactKeys.1.imp (fun h => ne_of_lt h)),
      exactKeys.2,Finset.card_image_of_injOn inj]
  change seek _ _ _ _ = liftKey S q
  by_cases h : q ∈ S
  · rw [seek,ite_eq_left (whereKey.mpr h),Nat.zero_add,liftKey,ite_eq_left h,
      Lane.index,ite_eq_left h,less_count exactKeys.1 (whereKey.mpr h),exactKeys.2]
    have split : ((S.image (bias b r)).filter (· < code b r x)) =
        (S.filter (· < q)).image (bias b r) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,lt⟩
        have := nonneg y hy
        change bias b r y < bias b r q at lt
        unfold bias at lt
        exact ⟨y,⟨hy,by omega⟩,rfl⟩
      · rintro ⟨y,⟨hy,lt⟩,rfl⟩
        have := nonneg y hy
        refine ⟨⟨_,hy,rfl⟩,?_⟩
        change bias b r y < bias b r q
        unfold bias;omega
    rw [split,Finset.card_image_of_injOn]
    exact inj.mono (Finset.filter_subset _ _)
  · rw [seek,ite_eq_right (h ∘ whereKey.mp),size,liftKey,ite_eq_right h]

theorem Exact.limit (exactKeys : Exact b z xs) : xs.length ≤ 2*r := by
  rw [←List.toFinset_card_of_nodup (show xs.Nodup from exactKeys.1.imp (fun h => ne_of_lt h)),
      exactKeys.2]
  exact Finset.card_image_le.trans (table_size _ _)

end WMI.GX.Net.Physical.Book.Link.Build
